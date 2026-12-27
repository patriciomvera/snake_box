import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s21678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516566568) (lf 57349) (lf 57349)) (node (lf 12550824083) (lf 1044957721042681906) (lf 12550824083) (lf 12550824083)) (node (lf 7852630117) (lf 7305712375291212873748) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 11745222791) (lf 1135007169977679926) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 1099000918718709842) (lf 1564855) (lf 1564855)) (node (lf 16175194345) (lf 891803991053746214) (lf 16175194345) (lf 16175194345)) (lf 3293521)) (node (node (lf 14563942549) (lf 8855401038958056620110) (lf 14563942549) (lf 14563942549)) (node (lf 1071978770998050958) (lf 7305739390291907379208) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950812216) (lf 9002902918560800620594) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3539321)) (node (node (lf 1564815) (lf 122608834625548) (lf 1564815) (lf 1564815)) (node (lf 16711885015) (lf 1098976173398310924) (lf 16711885015) (lf 16711885015)) (node (lf 2023647) (lf 127550328799292) (lf 2023647) (lf 2023647)) (lf 8855401004873196158992))) (node (node (node (lf 1105927) (lf 1135012667535654952) (lf 1105927) (lf 1105927)) (node (lf 101717107859607) (lf 127558314950716) (lf 101717107859607) (lf 101717107859607)) (node (lf 66528037642281) (lf 891794094777925652) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)) (node (node (lf 1543675923) (lf 7896134307331279798330) (lf 1543675923) (lf 1543675923)) (node (lf 12027664488512300269574) (lf 127558314983528) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 101159096746026) (lf 16577880275) (lf 16577880275)) (lf 3359067)) (node (node (lf 6107127827) (lf 1135024762163740756) (lf 6107127827) (lf 6107127827)) (node (lf 102158438020455122562727954) (lf 1098953083654209544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 1044932977333436466) (lf 8255135803) (lf 8255135803)) (lf 864770297587589136)) (node (node (lf 352291) (lf 1004393986301149204) (lf 352291) (lf 352291)) (node (lf 9224371956933029675162) (lf 127550328635404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 1099005860212703292) (lf 17249018097) (lf 17249018097)) (lf 1008901984511967260))) (node (node (node (lf 9740061023700435124228) (lf 1117024657037197352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 1098987168514957382) (lf 16711622839) (lf 16711622839)) (node (lf 68727060930667) (lf 81371108868116) (lf 68727060930667) (lf 68727060930667)) (lf 3391803)) (node (node (lf 14161436819) (lf 8043708263219759530048) (lf 14161436819) (lf 14161436819)) (node (lf 1908873) (lf 74774038544392) (lf 1908873) (lf 1908873)) (node (lf 16712114419) (lf 111056043720746) (lf 16712114419) (lf 16712114419)) (lf 3228009)) (node (node (lf 33537050976269) (lf 1117015867252473942) (lf 33537050976269) (lf 33537050976269)) (node (lf 64327672078421) (lf 828743699054886924) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329366077) (lf 8560199078488010473528) (lf 68727329366077) (lf 68727329366077)) (lf 9297861653864642740240)) (node (node (lf 57728185999399) (lf 122605479493652) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101304989) (lf 127550328799244) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1098989367538319434) (lf 3178761) (lf 3178761)) (lf 8855301932278463594524))) (node (node (node (lf 15944059559941) (lf 1080987067549089838) (lf 15944059559941) (lf 15944059559941)) (node (lf 104466155454618) (lf 122610042732624) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040943823) (lf 91266713206822) (lf 16040943823) (lf 16040943823)) (lf 3227975)) (node (node (lf 10256777044238822162438) (lf 8855419045659984740416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 129207314800843) (lf 747672312182259720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880247) (lf 828760191998033970) (lf 16577880247) (lf 16577880247)) (lf 3539313)) (node (node (lf 778267) (lf 1004393985495842824) (lf 778267) (lf 778267)) (node (lf 135804116164807) (lf 111055640805388) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 1098979471933669432) (lf 1056863) (lf 1056863)) (lf 864770298930003984)) (node (node (lf 1433745) (lf 105014501408806) (lf 1433745) (lf 1433745)) (node (lf 843877) (lf 747678906030800916) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 9003002015344788996178) (lf 3490065) (lf 3490065)) (lf 1008926173768138780)))) (node (node (node (node (lf 90119) (lf 102260219002920) (lf 90119) (lf 90119)) (node (lf 1515699) (lf 1004411580903374904) (lf 1515699) (lf 1515699)) (node (lf 7047274535) (lf 8117369114535909539860) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 9346855575561) (lf 1008926175512969270) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806492703664705601592) (lf 1044957723592818776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986913395) (lf 972868784883367974) (lf 7986913395) (lf 7986913395)) (lf 3277139)) (node (node (lf 12416458889) (lf 8855419053356566134862) (lf 12416458889) (lf 12416458889)) (node (lf 184725470322766) (lf 8117396129536604045320) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303956283609) (lf 945853783786258482) (lf 141303956283609) (lf 141303956283609)) (lf 3391869)) (node (node (lf 2214830097) (lf 115455096930316) (lf 2214830097) (lf 2214830097)) (node (lf 2040025) (lf 101160438923276) (lf 2040025) (lf 2040025)) (node (lf 9445859000902036996286) (lf 990907372917112892) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1117015862554853392))) (node (node (node (lf 2617434119) (lf 131948912214056) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 909835982755938374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282196226605860044840) (lf 972858889278554132) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522863)) (node (node (lf 5570224147) (lf 1080966172667183162) (lf 5570224147) (lf 5570224147)) (node (lf 15503843527) (lf 134155384815724) (lf 15503843527) (lf 15503843527)) (node (lf 16309182643) (lf 990893079265738794) (lf 16309182643) (lf 16309182643)) (lf 3490139)) (node (node (lf 12550643867) (lf 1135026961187029076) (lf 12550643867) (lf 12550643867)) (node (lf 133605361344659) (lf 1044909887320621064) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980598971) (lf 909828284765143096) (lf 16980598971) (lf 16980598971)) (lf 123158187737123)) (node (node (lf 56628540153895) (lf 105013293056020) (lf 56628540153895) (lf 56628540153895)) (node (lf 68725718605909) (lf 990900775847247884) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248821441) (lf 1098987168514834502) (lf 17248821441) (lf 17248821441)) (lf 1008906382558543900))) (node (node (node (lf 1122439) (lf 1008911881324724270) (lf 1122439) (lf 1122439)) (node (lf 16711688377) (lf 972888576562495562) (lf 16711688377) (lf 16711688377)) (node (lf 1639371844329750628) (lf 8560235087493820203028) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309885)) (node (node (lf 1243008891726479364) (lf 9298086860234290741312) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 58829979639883) (lf 6789068426640514777096) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 120952453726250) (lf 2023543) (lf 2023543)) (lf 3178861)) (node (node (lf 85837127663781805736280084) (lf 1117015867520909402) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12544308438262711230546) (lf 972858889278226444) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 114852675792889672658288700) (lf 990893079265935416) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 123154966315024)) (node (node (lf 1333122668064743462) (lf 860285396503117862) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 778331) (lf 1044950569250865164) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 990910671452045392) (lf 3293449) (lf 3293449)) (lf 7896134290838605381660))) (node (node (node (lf 1206980094371930122) (lf 9297996782744185028662) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35738222026781) (lf 127558314950736) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040714415) (lf 9002812839971183280166) (lf 16040714415) (lf 16040714415)) (lf 3162443)) (node (node (lf 1761431) (lf 1135030264285593664) (lf 1761431) (lf 1761431)) (node (lf 1802442) (lf 74772159741960) (lf 1802442) (lf 1802442)) (node (lf 2039929) (lf 8560118010396182773810) (lf 2039929) (lf 2039929)) (lf 3539315)) (node (node (lf 1319067) (lf 972852292678778888) (lf 1319067) (lf 1319067)) (node (lf 9076798002144061472918) (lf 127550328487948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 990900775847247932) (lf 974943) (lf 974943)) (lf 8855301925681393827856)) (node (node (lf 1974417) (lf 122608834625578) (lf 1974417) (lf 1974417)) (node (lf 942183) (lf 828743699055067156) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 9003002018643323879512) (lf 3178773) (lf 3178773)) (lf 1135030261869674524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369000722472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515669) (lf 5369225276) (lf 1515669) (lf 1515669)) (node (lf 15638257863) (lf 828743699323617300) (lf 15638257863) (lf 15638257863)) (lf 3506473)) (node (node (lf 44531361882121) (lf 9150666024534118629430) (lf 44531361882121) (lf 44531361882121)) (node (lf 1153027620231119008) (lf 1099000919121363032) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986896947) (lf 9002983976757023670310) (lf 7986896947) (lf 7986896947)) (lf 3490133)) (node (node (lf 972878685320429716) (lf 1117015866715603022) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1728595) (lf 891787497708158984) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 97863783284786) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 3539325)) (node (node (lf 12953329821) (lf 122610311200780) (lf 12953329821) (lf 12953329821)) (node (lf 104575551798932480008470554) (lf 1044936275599491084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067521) (lf 990910671452045372) (lf 8658067521) (lf 8658067521)) (lf 837755296490520604))) (node (node (node (lf 11208351879) (lf 1080981565829988392) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 972886377539240006) (lf 35737953558569) (lf 35737953558569)) (node (lf 16712081641) (lf 7453376399873705295892) (lf 16712081641) (lf 16712081641)) (lf 3309875)) (node (node (lf 10134659219) (lf 9150548933142830039098) (lf 10134659219) (lf 10134659219)) (node (lf 127008023109831) (lf 828737101985054728) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727329415253) (lf 111055640952874) (lf 68727329415253) (lf 68727329415253)) (lf 3514795)) (node (node (lf 12550627467) (lf 1117024657037197396) (lf 12550627467) (lf 12550627467)) (node (lf 133055538421906) (lf 972852293551194120) (lf 133055538421906) (lf 133055538421906)) (node (lf 16846250171) (lf 990893079265771576) (lf 16846250171) (lf 16846250171)) (lf 131948912214051)) (node (node (lf 127005338427527) (lf 1004413777510744084) (lf 127005338427527) (lf 127005338427527)) (node (lf 1567320846287716436) (lf 111056043720716) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3195139) (lf 1098987168515063878) (lf 3195139) (lf 3195139)) (lf 837755298235498524))) (node (node (node (lf 5033271307) (lf 963865983540953134) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 1044957722653294666) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584211051) (lf 9002983966861419020308) (lf 7584211051) (lf 7584211051)) (lf 3408193)) (node (node (lf 1243039678521843716) (lf 1080969471202066496) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12175328519691862294538) (lf 8559955857719852957704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 990910671452045354) (lf 8121147447) (lf 8121147447)) (lf 3309933)) (node (node (lf 120957017759898) (lf 1135039062526099568) (lf 120957017759898) (lf 120957017759898)) (node (lf 48934106587207) (lf 828753594659684364) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606975708) (lf 9002956965054864048184) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 6863008529720864587792)) (node (node (lf 10994736881380117200906) (lf 105014501015590) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 1098997064119549964) (lf 1827035) (lf 1827035)) (node (lf 3195149) (lf 1044956066809086032) (lf 3195149) (lf 3195149)) (lf 963856087936303132))) (node (node (node (lf 3154255887) (lf 8855301946572114755638) (lf 3154255887) (lf 3154255887)) (node (lf 1423205656064114716) (lf 134148203872319) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 70926084186217) (lf 9002839861568947552294) (lf 70926084186217) (lf 70926084186217)) (lf 3342667)) (node (node (lf 14429642887) (lf 963883575726997582) (lf 14429642887) (lf 14429642887)) (node (lf 61028197556295) (lf 6789203534629336137736) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 972875381952970802) (lf 66528306077785) (lf 66528306077785)) (lf 3277173)) (node (node (lf 1826977) (lf 74774039224328) (lf 1826977) (lf 1826977)) (node (lf 1549304248486510676) (lf 97860561813516) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105583) (lf 111056043720764) (lf 2105583) (lf 2105583)) (lf 8855364976076177129488)) (node (node (lf 63225878437907) (lf 118753631862826) (lf 63225878437907) (lf 63225878437907)) (node (lf 942115) (lf 81369229508628) (lf 942115) (lf 942115)) (node (lf 3293461) (lf 1044956067077619804) (lf 3293461) (lf 3293461)) (lf 927837185984806952)))) (node (node (node (node (lf 9799024774) (lf 981890277923356712) (lf 9799024774) (lf 9799024774)) (node (lf 1499191) (lf 120952655151164) (lf 1499191) (lf 1499191)) (node (lf 16577781927) (lf 8117396136133673811988) (lf 16577781927) (lf 16577781927)) (lf 3260715)) (node (node (lf 10035389081661512728584) (lf 1008911882130030650) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1630279) (lf 122610311331932) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 1098969576329019430) (lf 16577896691) (lf 16577896691)) (lf 3490135)) (node (node (lf 1269787) (lf 981902372551442516) (lf 1269787) (lf 1269787)) (node (lf 63227757748243) (lf 972852292208787464) (lf 63227757748243) (lf 63227757748243)) (node (lf 9445854496202495295672) (lf 972875383295377458) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 3441023)) (node (node (lf 1843361) (lf 14966161420) (lf 1843361) (lf 1843361)) (node (lf 121510733439131) (lf 111055640952844) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050873) (lf 1044956066809086012) (lf 17249050873) (lf 17249050873)) (lf 1080949679992406044))) (node (node (node (lf 1122313) (lf 1117012562409111592) (lf 1122313) (lf 1122313)) (node (lf 1405189058262908968) (lf 1044943972181205062) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7315742795) (lf 909808495837659156) (lf 7315742795) (lf 7315742795)) (lf 3506487)) (node (node (lf 12013723795) (lf 9298239979323086733370) (lf 12013723795) (lf 12013723795)) (node (lf 1630345) (lf 74772159496200) (lf 1630345) (lf 1630345)) (node (lf 13724936103172250681428) (lf 127550328635434) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3309923)) (node (node (lf 1286173) (lf 8855419057754612645974) (lf 1286173) (lf 1286173)) (node (lf 48933972369429) (lf 9003056017858387312648) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732019261) (lf 891813886658396216) (lf 68727732019261) (lf 68727732019261)) (lf 7084252365015470014480)) (node (node (lf 126455515504774) (lf 1004421474092253204) (lf 126455515504774) (lf 126455515504774)) (node (lf 16980353243) (lf 1098989367538040844) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 1098989367538090058) (lf 3293443) (lf 3293443)) (lf 9297996768450533867548))) (node (node (node (lf 13624270987) (lf 1116988373153251374) (lf 13624270987) (lf 13624270987)) (node (lf 67624059232299) (lf 115455096930384) (lf 67624059232299) (lf 67624059232299)) (node (lf 7449731119) (lf 1098959680724369428) (lf 7449731119) (lf 7449731119)) (lf 3522881)) (node (node (lf 1237015) (lf 1008923977160769600) (lf 1237015) (lf 1237015)) (node (lf 13893197963) (lf 6567788562548890320904) (lf 13893197963) (lf 13893197963)) (node (lf 16712130791) (lf 1098999263142838314) (lf 16712130791) (lf 16712130791)) (lf 3441009)) (node (node (lf 270351) (lf 12818571324) (lf 270351) (lf 270351)) (node (lf 103367511432038939215151174) (lf 1044926379994693644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754468896988) (lf 990893080339775544) (lf 140754468896988) (lf 140754468896988)) (lf 7084387473004291375120)) (node (node (lf 11745419407) (lf 972868785353195558) (lf 11745419407) (lf 11745419407)) (node (lf 1013431976714764448) (lf 127550597431308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 1099005860212703312) (lf 3326221) (lf 3326221)) (lf 1116978477548601372))) (node (node (node (lf 9731956871) (lf 981884780365381686) (lf 9731956871) (lf 9731956871)) (node (lf 516151) (lf 1004423677276291154) (lf 516151) (lf 516151)) (node (lf 13577312605488510992464) (lf 990883183661121574) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539279)) (node (node (lf 12416376969) (lf 1117005965339295822) (lf 12416376969) (lf 12416376969)) (node (lf 113813078204559) (lf 8117369107938839773192) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926621024313) (lf 1098976173398392882) (lf 70926621024313) (lf 70926621024313)) (lf 3375481)) (node (node (lf 1826971) (lf 122605478772748) (lf 1826971) (lf 1826971)) (node (lf 15101272279) (lf 972875381952888844) (lf 15101272279) (lf 15101272279)) (node (lf 2056431) (lf 1098989367538040892) (lf 2056431) (lf 2056431)) (lf 1080943082922999824)) (node (node (lf 11289920815357025861650) (lf 1004411580500721714) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990891) (lf 81371108556820) (lf 1990891) (lf 1990891)) (lf 3391773) (lf 1135002771930857512))))) (node (node (node (node (node (lf 90117) (lf 1080963973643681832) (lf 90117) (lf 90117)) (node (lf 16308986035) (lf 122607492759602) (lf 16308986035) (lf 16308986035)) (node (lf 1892455) (lf 7453286327881157722132) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 13892706439) (lf 8043744286519220420662) (lf 13892706439) (lf 13892706439)) (node (lf 1564847) (lf 990910671653404760) (lf 1564847) (lf 1564847)) (node (lf 17248952553) (lf 891803992932794406) (lf 17248952553) (lf 17248952553)) (lf 3342673)) (node (node (lf 12416360585) (lf 9150548944137946316878) (lf 12416360585) (lf 12416360585)) (node (lf 1071978770998018190) (lf 7453313342881852227592) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643491687329514818043960) (lf 909824986633027634) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 3187075)) (node (node (lf 1826959) (lf 122609103093772) (lf 1826959) (lf 1826959)) (node (lf 16711950553) (lf 101159096745996) (lf 16711950553) (lf 16711950553)) (node (lf 2023615) (lf 7248412732) (lf 2023615) (lf 2023615)) (lf 1008926172962832400))) (node (node (node (lf 1543577607) (lf 123159127375912) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669479) (lf 14966161468) (lf 135802102669479) (lf 135802102669479)) (node (lf 13282196226605860044900) (lf 909808493555843092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440943)) (node (node (lf 3422724115) (lf 1008919578711539770) (lf 3422724115) (lf 3422724115)) (node (lf 12027736546106338197510) (lf 1099005860212703327) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 909828284765110314) (lf 16577880243) (lf 16577880243)) (lf 3391835)) (node (node (lf 6107389979) (lf 123159932780628) (lf 6107389979) (lf 6107389979)) (node (lf 133605361377491) (lf 891787500258377736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 9003056040948131495986) (lf 16980599027) (lf 16980599027)) (lf 864770297789153296)) (node (node (lf 417827) (lf 122605478952980) (lf 417827) (lf 417827)) (node (lf 9224371956933029609626) (lf 7248248844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 134148204101692) (lf 17249018081) (lf 17249018081)) (lf 6863008536317934354460))) (node (node (node (lf 1188972292462395396) (lf 1135039055815114792) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953526455) (lf 1099000917913403462) (lf 12953526455) (lf 12953526455)) (node (lf 68727060930661) (lf 1098959680724140052) (lf 68727060930661) (lf 68727060930661)) (lf 3178813)) (node (node (lf 7748434236364146507923) (lf 1008919579114192960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15638143113) (lf 1098953083653816328) (lf 15638143113) (lf 15638143113)) (node (lf 16980549875) (lf 1044946171204288554) (lf 16980549875) (lf 16980549875)) (lf 3260777)) (node (node (lf 51129237020685) (lf 1135030265761988694) (lf 51129237020685) (lf 51129237020685)) (node (lf 51133264076821) (lf 81367887151116) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329235005) (lf 9002920936257845018680) (lf 68727329235005) (lf 68727329235005)) (lf 783705503087001616)) (node (node (lf 57727112241161) (lf 1098959680724262932) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980353181) (lf 7248412684) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 972892974139195472) (lf 3211529) (lf 3211529)) (lf 9150449837458353291292))) (node (node (node (lf 9887580933094851559428) (lf 1117015864568119342) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 137451705688242) (lf 120952655151184) (lf 137451705688242) (lf 137451705688242)) (node (lf 16040943791) (lf 6789203551122010554406) (lf 16040943791) (lf 16040943791)) (lf 3260743)) (node (node (lf 1237139) (lf 9298140903429819285568) (lf 1237139) (lf 1237139)) (node (lf 129207314768011) (lf 9002758780282980319240) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781975) (lf 828760193340211250) (lf 16577781975) (lf 16577781975)) (lf 3391859)) (node (node (lf 188431) (lf 1004411577682149384) (lf 188431) (lf 188431)) (node (lf 9076798002144061571270) (lf 5369053196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 909835981346619452) (lf 1007727) (lf 1007727)) (lf 7896071233846752313360)) (node (node (lf 1974447) (lf 122606687453222) (lf 1974447) (lf 1974447)) (node (lf 876645) (lf 8117315071340380995604) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 9003056058540317540434) (lf 3522833) (lf 3522833)) (lf 9298140883638609985564)))) (node (node (node (node (lf 155655) (lf 123157785034792) (lf 155655) (lf 155655)) (node (lf 1466517) (lf 101161445752888) (lf 1466517) (lf 1466517)) (node (lf 6912794663) (lf 8560090972305744085012) (lf 6912794663) (lf 6912794663)) (lf 3375401)) (node (node (lf 44531361898509) (lf 1080987068085960758) (lf 44531361898509) (lf 44531361898509)) (node (lf 96718788228421268288241696) (lf 118754504335448) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852679251) (lf 1044926379995037734) (lf 7852679251) (lf 7852679251)) (lf 3293523)) (node (node (lf 14564139145) (lf 9150566958536455831630) (lf 14564139145) (lf 14564139145)) (node (lf 184723389923344) (lf 8560117987306438590472) (lf 184723389923344) (lf 184723389923344)) (node (lf 141303956283577) (lf 972875381953134642) (lf 141303956283577) (lf 141303956283577)) (lf 3416479)) (node (node (lf 4362346525) (lf 122609640030220) (lf 4362346525) (lf 4362346525)) (node (lf 1794139) (lf 945857082320945164) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 1044950569250865212) (lf 2105473) (lf 2105473)) (lf 1135030261064368144))) (node (node (node (lf 4765048839) (lf 136347495596072) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 108858027147334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282196226605860028456) (lf 1044916484390223892) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162419)) (node (node (lf 3422773267) (lf 1135009369000935482) (lf 3422773267) (lf 3422773267)) (node (lf 13893165191) (lf 666607512983797768) (lf 13893165191) (lf 13893165191)) (node (lf 9224480056519836713138) (lf 1044936275599491114) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539291)) (node (node (lf 14698127515) (lf 131956428636244) (lf 14698127515) (lf 14698127515)) (node (lf 133055538446547) (lf 74774039101448) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315739) (lf 101160438956088) (lf 16846315739) (lf 16846315739)) (lf 123158187761728)) (node (node (lf 88859811120682653817520134) (lf 891794096455729172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398294557) (lf 1044943972181000204) (lf 51133398294557) (lf 51133398294557)) (node (lf 9482761497348356702400) (lf 9002983994349209714758) (lf 9482761497348356702400) (lf 9482761497348356702400)) (lf 9150404801462079504412))) (node (node (node (lf 1187977) (lf 8855301942174068244526) (lf 1187977) (lf 1187977)) (node (lf 2039993) (lf 1004421477716131914) (lf 2039993) (lf 2039993)) (node (lf 1639378441600868458) (lf 9002956945263654748180) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326269)) (node (node (lf 1243039678521843730) (lf 963875879145603136) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12175328519692063694914) (lf 666607515668217864) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147507) (lf 127550328799274) (lf 8121147507) (lf 8121147507)) (lf 3195245)) (node (node (lf 85837127663781805736280076) (lf 1135030266030424154) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12544308438262509879316) (lf 1044916484389896204) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672121417788) (lf 1044936275599687736) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080943082922639376)) (node (node (lf 10920940896786378440712) (lf 1004400584578973734) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 778327) (lf 990910671452045324) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1044953867785797712) (lf 3326217) (lf 3326217)) (lf 8043708243428550230044))) (node (node (node (lf 1206980094170578948) (lf 7600923349557583544374) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311931) (lf 7248412735) (lf 68723839311931) (lf 68723839311931)) (node (lf 1974385) (lf 828753594928267302) (lf 1974385) (lf 1974385)) (lf 3195211)) (node (node (lf 12282159251) (lf 9150666030031676768320) (lf 12282159251) (lf 12282159251)) (node (lf 44535523139655) (lf 1044909887320309768) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440393833) (lf 9002839868166017318962) (lf 66528440393833) (lf 66528440393833)) (lf 3178869)) (node (node (lf 1319063) (lf 990866691188293640) (lf 1319063) (lf 1319063)) (node (lf 9076798001593970114710) (lf 7248101388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 1044943972181000252) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 9150449830861283524624)) (node (node (lf 131954281660560) (lf 6375997482) (lf 131954281660560) (lf 131954281660560)) (node (lf 843811) (lf 81367887331348) (lf 843811) (lf 843811)) (node (lf 3195157) (lf 1044953868054364248) (lf 3195157) (lf 3195157)) (lf 9150666010240467468316)))) (node (node (node (node (lf 1138823) (lf 927847081589604392) (lf 1138823) (lf 1138823)) (node (lf 2007225) (lf 6375997500) (lf 2007225) (lf 2007225)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 44532435656713) (lf 9298276005921082507318) (lf 44532435656713) (lf 44532435656713)) (node (lf 581699) (lf 1044956066809110620) (lf 581699) (lf 581699)) (node (lf 8255332403) (lf 8560280133385698639910) (lf 8255332403) (lf 8255332403)) (lf 3359063)) (node (node (lf 972878684649324680) (lf 1135030265225117774) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 50033618231379) (lf 909801896486076424) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812229816) (lf 1098976173398556722) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 3359103)) (node (node (lf 15100813469) (lf 127550328922124) (lf 15100813469) (lf 15100813469)) (node (lf 104576584825608357357961242) (lf 101162317971468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 1044953867785797692) (lf 8658034801) (lf 8658034801)) (lf 864776894657396764))) (node (node (node (lf 11208417415) (lf 1117010363385823272) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 1004421477447696454) (lf 66524816023607) (lf 66524816023607)) (node (lf 136355549880550) (lf 891794097328144404) (lf 136355549880550) (lf 136355549880550)) (lf 3326259)) (node (node (lf 10403094675) (lf 1080987068354396218) (lf 10403094675) (lf 10403094675)) (node (lf 1035945575865442438) (lf 74770817318920) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727597867093) (lf 5369200682) (lf 68727597867093) (lf 68727597867093)) (lf 3162467)) (node (node (lf 14698111115) (lf 1135039055815114836) (lf 14698111115) (lf 14698111115)) (node (lf 1089990970954113170) (lf 8560280116893024223240) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846119099) (lf 1044936275599523896) (lf 16846119099) (lf 16846119099)) (lf 131948912214083)) (node (node (lf 127005875298439) (lf 81370236452884) (lf 127005875298439) (lf 127005875298439)) (node (lf 1567320846287667228) (lf 972888576092618764) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3219847) (lf 972888576092667978) (lf 3219847) (lf 3219847)) (lf 1008908581581832220))) (node (node (node (lf 5033385995) (lf 981880382318870574) (lf 5033385995) (lf 5033385995)) (node (lf 33539064487963) (lf 111057922941002) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584211047) (lf 990873289130475540) (lf 7584211047) (lf 7584211047)) (lf 3440961)) (node (node (lf 10537312403) (lf 1116998268757901376) (lf 10537312403) (lf 10537312403)) (node (lf 99740291233317385788735498) (lf 666607518889443336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896983) (lf 1044953867785797674) (lf 7986896983) (lf 7986896983)) (lf 3342701)) (node (node (lf 120956816408724) (lf 1135043460572610680) (lf 120956816408724) (lf 120956816408724)) (node (lf 48934106587159) (lf 91263491948556) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754468946164) (lf 8560262128882793775160) (lf 140754468946164) (lf 140754468946164)) (lf 7084369458605781860368)) (node (node (lf 1433647) (lf 122606687060006) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1044956066809085964) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 120953527566416) (lf 3244301) (lf 3244301)) (lf 981870486714220572))) (node (node (node (lf 5301739535) (lf 9150449851752004452406) (lf 5301739535) (lf 5301739535)) (node (lf 1423205656265465884) (lf 134148203995216) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 62129722695761) (lf 891803990382575654) (lf 62129722695761) (lf 62129722695761)) (lf 3359055)) (node (node (lf 14429905047) (lf 981897974504915022) (lf 14429905047) (lf 14429905047)) (node (lf 100949364644900102929465358) (lf 801715504489578504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 990889780730888242) (lf 66528306077753) (lf 66528306077753)) (lf 3309941)) (node (node (lf 1269911) (lf 1098953083654496264) (lf 1269911) (lf 1269911)) (node (lf 189121973370964) (lf 891810587452260364) (lf 189121973370964) (lf 189121973370964)) (node (lf 2105567) (lf 972888576092618812) (lf 2105567) (lf 2105567)) (lf 963849490866536464)) (node (node (lf 11289668611578869858322) (lf 122610311200810) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 106994141370981130044981282) (lf 972858889278406676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 9003056064037875679324) (lf 3326229) (lf 3326229)) (lf 963865983540641832)))) (node (node (node (node (lf 872488965) (lf 123158187737128) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 122610311200828) (lf 31339772796967) (lf 31339772796967)) (node (lf 15503777959) (lf 8560117993903508357140) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 10035389081661512712200) (lf 8855301948771138011194) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 56630687948871) (lf 1098999263142862940) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 828760191729549354) (lf 16846332147) (lf 16846332147)) (lf 3178841)) (node (node (lf 3959660571) (lf 123159664312404) (lf 3959660571) (lf 3959660571)) (node (lf 63228026183699) (lf 990866690986704904) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615707) (lf 9002983983354093436978) (lf 8389615707) (lf 8389615707)) (lf 3473791)) (node (node (lf 15100813457) (lf 134148203995148) (lf 15100813457) (lf 15100813457)) (node (lf 121510733373595) (lf 5369200652) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050865) (lf 120953527566396) (lf 17249050865) (lf 17249050865)) (lf 1116978477548240924))) (node (node (node (lf 22541129293831) (lf 131956428636200) (lf 22541129293831) (lf 22541129293831)) (node (lf 1405189058732695592) (lf 1044957722384859206) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 7315742763) (lf 972858889278717972) (lf 7315742763) (lf 7315742763)) (lf 3277113)) (node (node (lf 14161207443) (lf 9298276008120105762874) (lf 14161207443) (lf 14161207443)) (node (lf 15637995657) (lf 972852292208394248) (lf 15637995657) (lf 15637995657)) (node (lf 13724918087124272316500) (lf 134148203708458) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3342691)) (node (node (lf 15944730714125) (lf 9150566962934502342742) (lf 15944730714125) (lf 15944730714125)) (node (lf 64327672045651) (lf 1098953083654602760) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926889558077) (lf 9002902921859335503928) (lf 70926889558077) (lf 70926889558077)) (lf 702640712344371216)) (node (node (lf 126456052375686) (lf 1004423673115541524) (lf 126456052375686) (lf 126456052375686)) (node (lf 14832853149) (lf 115454224498700) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 9002983996548232970314) (lf 3318163) (lf 3318163)) (lf 7600923335263932383260))) (node (node (node (lf 13624369291) (lf 1135002771931168814) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 122609640030288) (lf 67623924949035) (lf 67623924949035)) (node (lf 16175194347) (lf 828753594659717158) (lf 16175194347) (lf 16175194347)) (lf 3547567)) (node (node (lf 5838659603) (lf 8855401031261475225664) (lf 5838659603) (lf 5838659603)) (node (lf 15772377291) (lf 747672308961034248) (lf 15772377291) (lf 15772377291)) (node (lf 16712130775) (lf 127550597431338) (lf 16712130775) (lf 16712130775)) (lf 3457393)) (node (node (lf 778273) (lf 127558314950719) (lf 778273) (lf 778273)) (node (lf 103367511432038939215151126) (lf 91266713174028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056891) (lf 9003002001051137835064) (lf 1056891) (lf 1056891)) (lf 1008908580776525840)) (node (node (lf 16040452263) (lf 1004421475300212774) (lf 16040452263) (lf 16040452263)) (node (lf 9445746397716005191840) (lf 1099005860212703244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 134148204101712) (lf 3375377) (lf 3375377)) (lf 1134992876326518812))) (node (node (node (lf 13892722831) (lf 123157516812342) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 1044950569250971730) (lf 516143) (lf 516143)) (node (lf 13577380161132323242064) (lf 1044926379994873894) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178833)) (node (node (lf 14564139159) (lf 1135020364117213262) (lf 14564139159) (lf 14564139159)) (node (lf 131405532684431) (lf 801715507710803976) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500640313) (lf 891810588123512882) (lf 66527500640313) (lf 66527500640313)) (lf 3424633)) (node (node (lf 1237135) (lf 105014500835340) (lf 1237135) (lf 1237135)) (node (lf 15101272279) (lf 990889780730806284) (lf 15101272279) (lf 15101272279)) (node (lf 2056415) (lf 115454224498748) (lf 2056415) (lf 2056415)) (lf 1116971880478834704)) (node (node (lf 12550856883) (lf 122607492530226) (lf 12550856883) (lf 12550856883)) (node (lf 16242262246) (lf 1098959680723828756) (lf 16242262246) (lf 16242262246)) (lf 3490077) (lf 837769590141796392))))) (node (node (node (node (node (lf 155653) (lf 1135007169977434152) (lf 155653) (lf 155653)) (node (lf 16308920467) (lf 1098976173398679602) (lf 16308920467) (lf 16308920467)) (node (lf 7449944167) (lf 801722102901522452) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 13892968591) (lf 1008923976489680950) (lf 13892968591) (lf 13892968591)) (node (lf 1581121) (lf 1004423677678944344) (lf 1581121) (lf 1581121)) (node (lf 140753663541480) (lf 9002902911963730853926) (lf 140753663541480) (lf 140753663541480)) (lf 3162451)) (node (node (lf 14563844233) (lf 9298122896727891165262) (lf 14563844233) (lf 14563844233)) (node (lf 8781650092016033906830) (lf 828737103596027912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445145505848) (lf 8560199075189475590194) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3219847)) (node (node (lf 8191210140627507527822) (lf 6375997452) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843417) (lf 891813885987192844) (lf 1843417) (lf 1843417)) (node (lf 1958111) (lf 134148203872316) (lf 1958111) (lf 1958111)) (lf 8855419019271705673744))) (node (node (node (lf 2617319431) (lf 1117005965339246632) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 134148203995196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282160193960349040680) (lf 81369229656084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457327)) (node (node (lf 5570207763) (lf 981886979388637242) (lf 5570207763) (lf 5570207763)) (node (lf 12027736550504384708614) (lf 1099005867393450088) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 101160438923306) (lf 16846315731) (lf 16846315731)) (lf 3440987)) (node (node (lf 10537361555) (lf 1080983764853276756) (lf 10537361555) (lf 10537361555)) (node (lf 120410953375891) (lf 909801898767892488) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 1098976173398786098) (lf 16980599019) (lf 16980599019)) (lf 79170474893328)) (node (node (lf 1368103) (lf 801722101760671764) (lf 1368103) (lf 1368103)) (node (lf 9224371956382669815962) (lf 134148203708428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 972886377069412422) (lf 17249018049) (lf 17249018049)) (lf 7084369465202851627036))) (node (node (node (lf 1188972292932182022) (lf 1135043453861691432) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16711622839) (lf 111057050402890) (lf 16711622839) (lf 16711622839)) (node (lf 13429788193594314408036) (lf 7969939277134040809492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244349)) (node (node (lf 1220629) (lf 8855365002464456196160) (lf 1220629) (lf 1220629)) (node (lf 127557845958792) (lf 666607514460258312) (lf 127557845958792) (lf 127557845958792)) (node (lf 16980582645) (lf 1098989367538040874) (lf 16980582645) (lf 16980582645)) (lf 3309929)) (node (node (lf 51131384569877) (lf 9150666042126304673878) (lf 51131384569877) (lf 51131384569877)) (node (lf 64327403610133) (lf 909808493555515404) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792364093) (lf 945857082321141816) (lf 68726792364093) (lf 68726792364093)) (lf 819734300642836496)) (node (node (lf 57728185999369) (lf 1099000914557960212) (lf 57728185999369) (lf 57728185999369)) (node (lf 1135030266232520860) (lf 134148203872268) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227913) (lf 990907372917112912) (lf 3227913) (lf 3227913)) (lf 9298023790048298139676))) (node (node (node (lf 9887580933094851559428) (lf 1008908583326662710) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998078618) (lf 122610311200848) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911055) (lf 801731998506172454) (lf 16040911055) (lf 16040911055)) (lf 3293511)) (node (node (lf 1237127) (lf 1080987068757049408) (lf 1237127) (lf 1237127)) (node (lf 1053962173398212746) (lf 828737101985300488) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577781943) (lf 7969822200036403380274) (lf 16577781943) (lf 16577781943)) (lf 3424627)) (node (node (lf 778263) (lf 74773166686216) (lf 778263) (lf 778263)) (node (lf 8191327264458147414166) (lf 118753161723916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007711) (lf 108857020432444) (lf 1007711) (lf 1007711)) (lf 8043645186436697161744)) (node (node (lf 1581201) (lf 1098983323579875366) (lf 1581201) (lf 1581201)) (node (lf 942181) (lf 747678909252026388) (lf 942181) (lf 942181)) (node (lf 3391763) (lf 1098993765584830546) (lf 3391763) (lf 3391763)) (lf 1080987066341130268)))) (node (node (node (node (lf 155659) (lf 1080966172666970152) (lf 155659) (lf 155659)) (node (lf 2007219) (lf 1004423675531460664) (lf 2007219) (lf 2007219)) (node (lf 16040927463) (lf 801722104780570644) (lf 16040927463) (lf 16040927463)) (lf 3424553)) (node (node (lf 44531361898505) (lf 1117015865104990262) (lf 44531361898505) (lf 44531361898505)) (node (lf 11806492703664705601568) (lf 122610042896472) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852679219) (lf 91266713518118) (lf 7852679219) (lf 7852679219)) (lf 3375445)) (node (node (lf 828750302433935496) (lf 9298140911126400680014) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1513271052884099088) (lf 828737105475076104) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136905641107641) (lf 990889780731052082) (lf 136905641107641) (lf 136905641107641)) (lf 3441021)) (node (node (lf 4362346513) (lf 118753631862796) (lf 4362346513) (lf 4362346513)) (node (lf 51133398278219) (lf 972878680487821324) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 115455969345596) (lf 8658067577) (lf 8658067577)) (lf 783712100156768284))) (node (node (node (lf 10134560903) (lf 138546787287080) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 122608834707526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175145191) (lf 81371108704276) (lf 16175145191) (lf 16175145191)) (lf 3227955)) (node (node (lf 5570453523) (lf 8043744288718243676218) (lf 5570453523) (lf 5570453523)) (node (lf 15503909063) (lf 747672307484426248) (lf 15503909063) (lf 15503909063)) (node (lf 2007157) (lf 101162317971498) (lf 2007157) (lf 2007157)) (lf 3277149)) (node (node (lf 12550627475) (lf 136354475212884) (lf 12550627475) (lf 12550627475)) (node (lf 119861130453138) (lf 1098953083654373384) (lf 119861130453138) (lf 119861130453138)) (node (lf 16846315707) (lf 945857082320977976) (lf 16846315707) (lf 16846315707)) (lf 113255335444515)) (node (node (lf 100617059360903) (lf 1004411578487455764) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725718605853) (lf 108858899480588) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 1044943972449714246) (lf 3162371) (lf 3162371)) (lf 9297978754052024352796))) (node (node (node (lf 1006739467) (lf 9150449847353957941294) (lf 1006739467) (lf 1006739467)) (node (lf 16711688377) (lf 990902975072010314) (lf 16711688377) (lf 16711688377)) (node (lf 1639378441399517284) (lf 8117540251321749930004) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 981890277923520576) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12175256455500754599946) (lf 666607517010395144) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 7248412714) (lf 8121147495) (lf 8121147495)) (lf 3244397)) (node (node (lf 87971467575444) (lf 9150666044325327929434) (lf 87971467575444) (lf 87971467575444)) (node (lf 12544308438262711230484) (lf 81371108376588) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067245789) (lf 101162318168120) (lf 139105067245789) (lf 139105067245789)) (lf 1116971880478474256)) (node (node (lf 1333122668064743432) (lf 860288695038050342) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 778319) (lf 1044953867785797644) (lf 778319) (lf 778319)) (node (lf 3391755) (lf 118754504278096) (lf 3391755) (lf 3391755)) (lf 1008919576698273820))) (node (node (node (lf 1206980094371930116) (lf 864791189650931766) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 68723570860061) (lf 7248535632) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129856946281) (lf 828753596270444582) (lf 62129856946281) (lf 62129856946281)) (lf 3244363)) (node (node (lf 14429642899) (lf 9298239982621621616704) (lf 14429642899) (lf 14429642899)) (node (lf 61028331806795) (lf 74774038790152) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528440295481) (lf 909824986230259762) (lf 66528440295481) (lf 66528440295481)) (lf 3195253)) (node (node (lf 1319055) (lf 1044909887320743944) (lf 1319055) (lf 1319055)) (node (lf 1777753) (lf 134148203560972) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 108858899480636) (lf 2105595) (lf 2105595)) (lf 9298023783451228373008)) (node (node (lf 1466419) (lf 14965932074) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 891794094777778196) (lf 942187) (lf 942187)) (node (lf 3227925) (lf 9003056061838852423768) (lf 3227925) (lf 3227925)) (lf 9298239962830412316700)))) (node (node (node (node (lf 1204359) (lf 105558753935400) (lf 1204359) (lf 1204359)) (node (lf 2007189) (lf 14965932092) (lf 2007189) (lf 2007189)) (node (lf 16040911015) (lf 828743700665794580) (lf 16040911015) (lf 16040911015)) (lf 3195179)) (node (node (lf 10035389073414974177288) (lf 7600923351756606799930) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 614467) (lf 1044957723861254236) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 1044926380263669798) (lf 7718199347) (lf 7718199347)) (lf 3408215)) (node (node (lf 972878685320429704) (lf 9150666037728258162766) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 47834460741651) (lf 74772159889416) (lf 47834460741651) (lf 47834460741651)) (node (lf 9187586568371679461560) (lf 8117540267814424346674) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 3383707)) (node (node (lf 1319057) (lf 127558314950668) (lf 1319057) (lf 1319057)) (node (lf 104576584825608357357895706) (lf 1098979471933243404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 118754504278076) (lf 8658034753) (lf 8658034753)) (lf 85767544438812))) (node (node (node (lf 13356032135) (lf 123159932780584) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136297) (lf 990900776048754758) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925227) (lf 9002902902068126203924) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 12013707411) (lf 1117015865373425722) (lf 12013707411) (lf 12013707411)) (node (lf 1777863) (lf 891787497707765768) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 118753161871402) (lf 66528306045013) (lf 66528306045013)) (lf 3195235)) (node (node (lf 14698373275) (lf 1135043453861691476) (lf 14698373275) (lf 14698373275)) (node (lf 51133264076883) (lf 990866692060708872) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298289549712696230074) (lf 101162318004280) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 136347495596067)) (node (node (lf 100067236438150) (lf 122605479264276) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101305051) (lf 1044946171204288524) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 1044946171204337738) (lf 3227907) (lf 3227907)) (lf 8855274910680699322396))) (node (node (node (lf 5033517067) (lf 123156979941422) (lf 5033517067) (lf 5033517067)) (node (lf 67624059232307) (lf 1098989367538212938) (lf 67624059232307) (lf 67624059232307)) (node (lf 7584211023) (lf 1044916484659019796) (lf 7584211023) (lf 7584211023)) (lf 3473729)) (node (node (lf 1220755) (lf 1135012667535818816) (lf 1220755) (lf 1220755)) (node (lf 14698537163) (lf 9002677715489687502856) (lf 14698537163) (lf 14698537163)) (node (lf 7986667575) (lf 1098997064119549994) (lf 7986667575) (lf 7986667575)) (lf 3285391)) (node (node (lf 120957017759892) (lf 12818571306) (lf 120957017759892) (lf 120957017759892)) (node (lf 65426781003847) (lf 91264834125836) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754468946140) (lf 972878681830260792) (lf 140754468946140) (lf 140754468946140)) (lf 1008906381753237520)) (node (node (lf 11142328850567594852366) (lf 1004411579695415334) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827023) (lf 120953527566348) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 1098999263142838352) (lf 3260685) (lf 3260685)) (lf 123155771981852))) (node (node (node (lf 5301985295) (lf 9298023804341949300790) (lf 5301985295) (lf 5301985295)) (node (lf 532543) (lf 134155384815696) (lf 532543) (lf 532543)) (node (lf 70926084186193) (lf 91264834306086) (lf 70926084186193) (lf 70926084186193)) (lf 3408207)) (node (node (lf 10134659209) (lf 123159127425102) (lf 10134659209) (lf 10134659209)) (node (lf 100949364644900102929432590) (lf 7453286321284087955464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305946681) (lf 1044932977064640562) (lf 66528305946681) (lf 66528305946681)) (lf 3342709)) (node (node (lf 1269903) (lf 1099000913752653832) (lf 1269903) (lf 1269903)) (node (lf 1549304248486510676) (lf 909824986230177804) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105535) (lf 1044946171204288572) (lf 2105535) (lf 2105535)) (lf 981863889644453904)) (node (node (lf 11289920815357227327522) (lf 14966161450) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1925351) (lf 990873288056324116) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 1098999263142969436) (lf 3227927) (lf 3227927)) (lf 981880382318559272)))) (node (node (node (node (lf 1409359877) (lf 1080969471201902632) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 127550328660028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076870068535266164902) (lf 828743702544842772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 87970662170760) (lf 9150449853951027707962) (lf 87970662170760) (lf 87970662170760)) (node (lf 56630687883271) (lf 1099000919389798492) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662547) (lf 97861903990826) (lf 16443662547) (lf 16443662547)) (lf 3211609)) (node (node (lf 6107144219) (lf 1080981565829988436) (lf 6107144219) (lf 6107144219)) (node (lf 102158438020456222141603906) (lf 1044909887320457224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 8560280139982768406578) (lf 8389615675) (lf 8389615675)) (lf 3506559)) (node (node (lf 15101075617) (lf 134155384815628) (lf 15101075617) (lf 15101075617)) (node (lf 9224371956933029675210) (lf 118753161871372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050849) (lf 1098999263142838332) (lf 17249050849) (lf 17249050849)) (lf 1134992876326158364))) (node (node (node (lf 22541129293829) (lf 136354475212840) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953526455) (lf 108858899685446) (lf 12953526455) (lf 12953526455)) (node (lf 7181262891) (lf 990873288056635412) (lf 7181262891) (lf 7181262891)) (lf 3326265)) (node (node (lf 12013756563) (lf 927847081992372288) (lf 12013756563) (lf 12013756563)) (node (lf 1908953) (lf 990866690986311688) (lf 1908953) (lf 1908953)) (node (lf 13724936101522781798484) (lf 108857020432426) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3178857)) (node (node (lf 18143888187405) (lf 9298140915524447191126) (lf 18143888187405) (lf 18143888187405)) (node (lf 51132995624981) (lf 81366679191564) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926889492541) (lf 909828285167910968) (lf 70926889492541) (lf 70926889492541)) (lf 1008892088101863440)) (node (node (lf 1035927981531652230) (lf 1044916484390510612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 139103053766813) (lf 118753162035212) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 1044946171472969802) (lf 3326211) (lf 3326211)) (lf 864776895999770652))) (node (node (node (lf 111061010333835) (lf 1008923975952810030) (lf 111061010333835) (lf 111061010333835)) (node (lf 94905178124558541550665754) (lf 118753162035263) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175194343) (lf 91264834158630) (lf 16175194343) (lf 16175194343)) (lf 3162439)) (node (node (lf 5838659591) (lf 9298122889031309770816) (lf 5838659591) (lf 5838659591)) (node (lf 14698504331) (lf 747672310303211528) (lf 14698504331) (lf 14698504331)) (node (lf 16712130743) (lf 1099005860212703274) (lf 16712130743) (lf 16712130743)) (lf 3482023)) (node (node (lf 221207) (lf 666607518017028104) (lf 221207) (lf 221207)) (node (lf 103367511432038389123694614) (lf 101158828195852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056887) (lf 1044936275868319800) (lf 1056887) (lf 1056887)) (lf 8855274904083629555728)) (node (node (lf 1071961176664227982) (lf 1004423674323501094) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1153045214564941984) (lf 134148204101644) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 8117540285406610391122) (lf 3440913) (lf 3440913)) (lf 8043744272225569259548))) (node (node (node (lf 11745222795) (lf 1080963973643927606) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 1044957723190165586) (lf 1581247) (lf 1581247)) (node (lf 13577380161132323209296) (lf 91266713354278) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3211601)) (node (node (lf 10805747849) (lf 8043744299713359953998) (lf 10805747849) (lf 10805747849)) (node (lf 1071978770998051014) (lf 9002812823478508863496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445950943320) (lf 8560181060790966075442) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3449251)) (node (node (lf 1564823) (lf 122606686879756) (lf 1564823) (lf 1564823)) (node (lf 16711885015) (lf 1044932977064558604) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 118753162035260) (lf 2056383) (lf 2056383)) (lf 1134986279256752144)) (node (node (lf 12282388627) (lf 1004418177570586674) (lf 12282388627) (lf 12282388627)) (node (lf 7315726437) (lf 6789203541226405904404) (lf 7315726437) (lf 7315726437)) (lf 3522845) (lf 864791188308672552))))) (node (node (node (node (node (lf 548869) (lf 864793387331960872) (lf 548869) (lf 548869)) (node (lf 1089973376620322962) (lf 1099000916571226162) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7047274567) (lf 7969795161945964691476) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 1187857) (lf 8855401025763917086774) (lf 1187857) (lf 1187857)) (node (lf 70922862567457) (lf 1044953867785855064) (lf 70922862567457) (lf 70922862567457)) (node (lf 1990771) (lf 909818391442309158) (lf 1990771) (lf 1990771)) (lf 3195219)) (node (node (lf 14564139157) (lf 1008926177123582030) (lf 14564139157) (lf 14564139157)) (node (lf 62127843434513) (lf 7969822176946659196936) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775554777) (lf 909824988512075826) (lf 136905775554777) (lf 136905775554777)) (lf 3375485)) (node (node (lf 1318945) (lf 14965932044) (lf 1318945) (lf 1318945)) (node (lf 16711950553) (lf 909828284765110284) (lf 16711950553) (lf 16711950553)) (node (lf 1958079) (lf 972892974139195452) (lf 1958079) (lf 1958079)) (lf 1080987065535823888))) (node (node (node (lf 4764803079) (lf 15033073704) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 134155384815676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282196222757368004648) (lf 945837291111677972) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506479)) (node (node (lf 3422740499) (lf 123157785247802) (lf 3422740499) (lf 3422740499)) (node (lf 14430101703) (lf 134148204101727) (lf 14430101703) (lf 14430101703)) (node (lf 16846315699) (lf 972878680487821354) (lf 16846315699) (lf 16846315699)) (lf 3473755)) (node (node (lf 10537361547) (lf 1117012562409111636) (lf 10537361547) (lf 10537361547)) (node (lf 133605092909203) (lf 972852292208951304) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 891813885987225656) (lf 16980599003) (lf 16980599003)) (lf 5637472291)) (node (node (lf 30239724216359) (lf 801722103908155412) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810525) (lf 108857020432396) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 108858899562566) (lf 17248952545) (lf 17248952545)) (lf 819740899725983772))) (node (node (node (lf 1188972292932182020) (lf 864786791604420654) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1581241) (lf 122609103142986) (lf 1581241) (lf 1581241)) (node (lf 13429788193594314408036) (lf 8117513229723985657876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277117)) (node (node (lf 46731190509587) (lf 9150512907644345892928) (lf 46731190509587) (lf 46731190509587)) (node (lf 1663051) (lf 6567707497755597504520) (lf 1663051) (lf 1663051)) (node (lf 138555110105330) (lf 118753162035242) (lf 138555110105330) (lf 138555110105330)) (lf 3342697)) (node (node (lf 51131384569869) (lf 1080987070501879898) (lf 51131384569869) (lf 51131384569869)) (node (lf 64327672045589) (lf 81369229328396) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419804) (lf 972878680488017976) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 864770297587630096)) (node (node (lf 1333096278779019272) (lf 105014500868134) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1826911) (lf 972892974139195404) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 1098993765584617552) (lf 3260681) (lf 3260681)) (lf 927827290783072284))) (node (node (node (lf 1206973497100812292) (lf 8855274924974350483510) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 137451705688218) (lf 127550328922192) (lf 137451705688218) (lf 137451705688218)) (node (lf 16040911023) (lf 8560090982201348735014) (lf 16040911023) (lf 16040911023)) (lf 3342663)) (node (node (lf 1499287) (lf 1117015865776078912) (lf 1499287) (lf 1499287)) (node (lf 1810635) (lf 74770817564680) (lf 1810635) (lf 1810635)) (node (lf 16577650871) (lf 8117396152626348228658) (lf 16577650871) (lf 16577650871)) (lf 3506547)) (node (node (lf 86441664369572614215221262) (lf 945830694914506760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9076798002144061571222) (lf 120952453414924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 972886377069330492) (lf 974959) (lf 974959)) (lf 1008911879311458320)) (node (node (lf 1974465) (lf 1099000915765919782) (lf 1974465) (lf 1974465)) (node (lf 876647) (lf 801722100888190996) (lf 876647) (lf 876647)) (node (lf 3490067) (lf 990910672525819992) (lf 3490067) (lf 3490067)) (lf 1117015863360159772)))) (node (node (node (node (lf 548875) (lf 1116994970222805032) (lf 548875) (lf 548875)) (node (lf 16443138197) (lf 122608834625596) (lf 16443138197) (lf 16443138197)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (lf 3457321)) (node (node (lf 18143082815497) (lf 1135030263614505014) (lf 18143082815497) (lf 18143082815497)) (node (lf 11806492703664705568800) (lf 1098997064119607384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986896979) (lf 1098969576328790054) (lf 7986896979) (lf 7986896979)) (lf 3424597)) (node (node (lf 972865490509791368) (lf 1080987069696573518) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 184725470322704) (lf 9002839845076273135624) (lf 184725470322704) (lf 184725470322704)) (node (lf 9445854497302812360920) (lf 1044932977064804402) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 3506557)) (node (node (lf 1319069) (lf 122610042732556) (lf 1319069) (lf 1319069)) (node (lf 104576584825608357357961290) (lf 990893079265738764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067569) (lf 1098993765584617532) (lf 8658067569) (lf 8658067569)) (lf 819740897712603164))) (node (node (node (lf 11208302727) (lf 123159664312360) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 1004418178912763974) (lf 1515577) (lf 1515577)) (node (lf 16712016103) (lf 1098959680723976212) (lf 16712016103) (lf 16712016103)) (lf 3277107)) (node (node (lf 82814444134824463330082835) (lf 1008923976758116410) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 14430036103) (lf 801715503818178568) (lf 14430036103) (lf 14430036103)) (node (lf 66528306159701) (lf 1098979471933243434) (lf 66528306159701) (lf 66528306159701)) (lf 3318163)) (node (node (lf 14698111123) (lf 138553498501204) (lf 14698111123) (lf 14698111123)) (node (lf 133055269986450) (lf 9002956938666584981512) (lf 133055269986450) (lf 133055269986450)) (node (lf 16846250203) (lf 972878680487854136) (lf 16846250203) (lf 16846250203)) (lf 1080977167783411747)) (node (node (lf 127005875364007) (lf 909808494965243924) (lf 127005875364007) (lf 127005875364007)) (node (lf 68725718556701) (lf 1098987168514752524) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075)) (lf 7084387479601361141788))) (node (node (node (lf 2885787659) (lf 927837186387722286) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 1044946171204460618) (lf 1531963) (lf 1531963)) (node (lf 1639378441600868452) (lf 972858890620960788) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375425)) (node (node (lf 10182981046450943836164) (lf 123158187900992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12175328513094792527882) (lf 8117233999950018412552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 134148203872298) (lf 8121147479) (lf 8121147479)) (lf 3260781)) (node (node (lf 990879889489084564) (lf 1117024664016584816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1761367) (lf 1098959680723648524) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 1098979471933440056) (lf 141304224719069) (lf 141304224719069)) (lf 783705505637187600)) (node (node (lf 10994736874783047434250) (lf 1004403883113906214) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 118754504278028) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 1098997064119550032) (lf 3178765) (lf 3178765)) (lf 9150512887853136592924))) (node (node (node (lf 1171471) (lf 1008911881861595190) (lf 1171471) (lf 1171471)) (node (lf 68723839311901) (lf 14966161488) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856946257) (lf 828753598149492774) (lf 62129856946257) (lf 62129856946257)) (lf 3293515)) (node (node (lf 12282159239) (lf 9298276011418640646208) (lf 12282159239) (lf 12282159239)) (node (lf 44535523139599) (lf 1098953083654062088) (lf 44535523139599) (lf 44535523139599)) (node (lf 70926621122665) (lf 97861904072754) (lf 70926621122665) (lf 70926621122665)) (lf 3228021)) (node (node (lf 1564833) (lf 1044957718224109576) (lf 1564833) (lf 1564833)) (node (lf 66526426882133) (lf 828760191729549324) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105591) (lf 1098987168514752572) (lf 2105591) (lf 2105591)) (lf 927820693713305616)) (node (node (lf 63225878470707) (lf 122609640030250) (lf 63225878470707) (lf 63225878470707)) (node (lf 876611) (lf 909808493555695636) (lf 876611) (lf 876611)) (node (lf 3277077) (lf 1098997064119713880) (lf 3277077) (lf 3277077)) (lf 9298275991627431346204)))) (node (node (node (node (lf 1204363) (lf 963875879145439272) (lf 1204363) (lf 1204363)) (node (lf 134152768077972) (lf 122609640030268) (lf 134152768077972) (lf 134152768077972)) (node (lf 16577781959) (lf 7969822183543728963604) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 10035389081661512728588) (lf 864793388674187322) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 680003) (lf 120953527591004) (lf 680003) (lf 680003)) (node (lf 111830139851395719213236274) (lf 9003056034351061729318) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3424599)) (node (node (lf 972878685320413320) (lf 9298276019115222040654) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 63228026216531) (lf 945830694041911304) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445854497302006923448) (lf 8560262125584258891826) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 3408255)) (node (node (lf 1581217) (lf 7248535564) (lf 1581217) (lf 1581217)) (node (lf 138003542139091) (lf 108856349261836) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 1098997064119550012) (lf 8657969217) (lf 8657969217)) (lf 123155771621404))) (node (node (node (lf 7305658333200028598407) (lf 1080983764853276712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023593) (lf 1004423676470984774) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449976939) (lf 8560199058696801173524) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 14161191059) (lf 1135030263882940474) (lf 14161191059) (lf 14161191059)) (node (lf 1908935) (lf 909801896485683208) (lf 1908935) (lf 1908935)) (node (lf 13724936103172250681444) (lf 120952453562410) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260771)) (node (node (lf 8043618171440365453450) (lf 1008926177660452950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 64327403610195) (lf 1044909887589253128) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 1098979471933276216) (lf 2072701) (lf 2072701)) (lf 6862891436130552741904)) (node (node (lf 126456052433063) (lf 1004418175557320724) (lf 126456052433063) (lf 126456052433063)) (node (lf 139103322218715) (lf 111057922768908) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 111057922818122) (lf 3285391) (lf 3285391)) (lf 9150422815860589019164))) (node (node (node (lf 80396297311661228071944203) (lf 1080959575597416494) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33539064422427) (lf 1099000918181838922) (lf 33539064422427) (lf 33539064422427)) (node (lf 7584210991) (lf 9003056024455457079316) (lf 7584210991) (lf 7584210991)) (lf 3506497)) (node (node (lf 1286293) (lf 8043744292016778559552) (lf 1286293) (lf 1286293)) (node (lf 15772278987) (lf 747672307753074696) (lf 15772278987) (lf 15772278987)) (node (lf 16712130803) (lf 1044956066809085994) (lf 16712130803) (lf 16712130803)) (lf 3375473)) (node (node (lf 270359) (lf 105015306608690) (lf 270359) (lf 270359)) (node (lf 47834326425623) (lf 990883183660941324) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105000128732) (lf 9002983986652628320312) (lf 139105000128732) (lf 139105000128732)) (lf 9150404794865009737744)) (node (node (lf 11142328850567594819598) (lf 1004418176765280294) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1153045214564942040) (lf 1098999263142838284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 127550597431376) (lf 3293453) (lf 3293453)) (lf 1080949679992766492))) (node (node (node (lf 9731956875) (lf 9150512902146787754038) (lf 9731956875) (lf 9731956875)) (node (lf 516155) (lf 1004421478253002834) (lf 516155) (lf 516155)) (node (lf 13577380161132323242088) (lf 972868784883204134) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127)) (node (node (lf 14563860629) (lf 1080977167783460942) (lf 14563860629) (lf 14563860629)) (node (lf 131405532717255) (lf 801715505831755784) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621024345) (lf 97863783120946) (lf 70926621024345) (lf 70926621024345)) (lf 3252619)) (node (node (lf 1564827) (lf 81370235961356) (lf 1564827) (lf 1564827)) (node (lf 189124053770326) (lf 97861903990796) (lf 189124053770326) (lf 189124053770326)) (node (lf 2056439) (lf 111057922768956) (lf 2056439) (lf 2056439)) (lf 123154966675472)) (node (node (lf 11289920813158002606098) (lf 134155384815658) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 1044916484390076436) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 1099005860212736104) (lf 3375389) (lf 3375389)) (lf 123156979630120)))) (node (node (node (node (lf 1409392645) (lf 1116998268757737512) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407757334) (lf 127550328922172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1908841) (lf 9002839851673342902292) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 1204243) (lf 9298023806540972556346) (lf 1204243) (lf 1204243)) (node (lf 12027736550504854511682) (lf 127550597431391) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662515) (lf 1098976173398310954) (lf 16443662515) (lf 16443662515)) (lf 3227993)) (node (node (lf 3959644179) (lf 1117010363385823316) (lf 3959644179) (lf 3959644179)) (node (lf 102158438002440724053245970) (lf 74774038937608) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332411) (lf 990889781804892210) (lf 8255332411) (lf 8255332411)) (lf 3539327)) (node (node (lf 319523) (lf 860278798225293332) (lf 319523) (lf 319523)) (node (lf 8191345281055680184474) (lf 120952453562380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050817) (lf 127550597431356) (lf 17249050817) (lf 17249050817)) (lf 783712102706954268))) (node (node (node (lf 1188959098322862084) (lf 138553498501160) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515703) (lf 122608834936902) (lf 1515703) (lf 1515703)) (node (lf 137454927306954) (lf 1044916484390387732) (lf 137454927306954) (lf 137454927306954)) (lf 3359035)) (node (node (lf 14161240211) (lf 7896134310629814681664) (lf 14161240211) (lf 14161240211)) (node (lf 1777801) (lf 1044909887320064008) (lf 1777801) (lf 1777801)) (node (lf 13724936103172250566740) (lf 1044943972181000234) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3211625)) (node (node (lf 33537319477269) (lf 1080987070233444438) (lf 33537319477269) (lf 33537319477269)) (node (lf 64327135158293) (lf 801722100888010764) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 7969903268128231079992) (lf 68727329366109) (lf 68727329366109)) (lf 9150287701274697891856)) (node (node (lf 31338833174537) (lf 1044957719029415956) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980386013) (lf 120952453726220) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 9003056054142271029322) (lf 3350935) (lf 3350935)) (lf 1008911880116764700))) (node (node (node (lf 15944059559947) (lf 1008926174976098350) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550600218) (lf 118753631862864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16175194319) (lf 1044926379994726438) (lf 16175194319) (lf 16175194319)) (lf 3211591)) (node (node (lf 5838921751) (lf 1008926176184057920) (lf 5838921751) (lf 5838921751)) (node (lf 15772246155) (lf 8117315064743311228936) (lf 15772246155) (lf 15772246155)) (node (lf 16577880279) (lf 134148204101674) (lf 16577880279) (lf 16577880279)) (lf 3506545)) (node (node (lf 221199) (lf 1004384089891045384) (lf 221199) (lf 221199)) (node (lf 119311441748167) (lf 108856349114380) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056879) (lf 9003056044246666379320) (lf 1056879) (lf 1056879)) (lf 9297996761853464100880)) (node (node (lf 1581231) (lf 1044926379995160614) (lf 1581231) (lf 1581231)) (node (lf 1153045214564909216) (lf 6567788569145960087572) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 9002984000946279481426) (lf 3457297) (lf 3457297)) (lf 1008923974744850460))) (node (node (node (lf 13892706443) (lf 1116992771199762486) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 1098993765584724050) (lf 1564859) (lf 1564859)) (node (lf 13577380161132188991568) (lf 1098969576328626214) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244369)) (node (node (lf 12416458901) (lf 1008923978100293710) (lf 12416458901) (lf 12416458901)) (node (lf 999912930287337614) (lf 828737102253850632) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445950943288) (lf 891810590002561074) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3506553)) (node (node (lf 1826967) (lf 122607894986764) (lf 1826967) (lf 1826967)) (node (lf 1777879) (lf 97863783038988) (lf 1777879) (lf 1777879)) (node (lf 2023663) (lf 120952453726268) (lf 2023663) (lf 2023663)) (lf 1008923973939544080)) (node (node (lf 16308953267) (lf 1004423675128807474) (lf 16308953267) (lf 16308953267)) (node (lf 7852597349) (lf 801722101559345172) (lf 7852597349) (lf 7852597349)) (lf 3359007) (lf 100061195714600))))))
set_option maxRecDepth 524288 in
private def p21678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c38446a38e161a8a320c70b0c811ade38a86b68b9b1c542e646a18e2a1a82349c7150d2519ce38a86728c7f1c5431f46358e2a18d236ac6d50de11ab636a86ac8c8f1b54323463b8daa18ea33fc6f70cfd19b637b866c8c8b1bdc32245d38dee174a34ec7050d3919f6382867c8c071c0c30145ad8e0616b2342c7030d0915ae38d856a8dcb1c7c2b546e38e2e15aa35dc71d0ad51ae638c856a8d6f1c4c2b544978dd2125a35ac6e5092d1ace37384968c0f1b8c24b43f38d6e0fca302c6b507e5180e35983f28bff1aec1f945f58d720fca0b3c60502cd179e30381668bcb180c0b345cd8bfe059a070c5f501c102be2f380ae8b7b179405740578b9a015a008c5bd002116e62dc80108b6b16d400845b18b6200422d6c5ad0021097613b825c84bf09dc12f439387920e4a1acc3cb06b10d6e1e5835a86bb0f2c1ae42f5879a0bd2166c29505990b4614a82d085970a541654321852e0c8275dc27f1d750f7e1e783de9d2309f47484e7787a639da738c2471c3506c621e8e70810302040d84e5589523952720c2931c8102ce13f80b29c0f0ef470341dd85060772182c3d506090e761e8839c85ff0f5417f42fd87aa0bf2181c3d50605089e140822684570a04115422d850208b276cc27f04c5098613f826086d70f4c1b5436987a60da21b3c3d306cd08a6140822886c70f4c1b1436587a60d92148c27d05210f6e1e783da9c03117c70043a587a20e921d0c3d107410e7e1e8839e87470f441d143d9879e0f621ebc3cf07ad0f761e783dc9d9309147644ec586fe3b12711c3d31c4538a61408e289daf1c2c38485488c0318040b3460d8dfa183234cc6b10d3118de37e86369dab38740fb4ed38be21bca768c0311d9606e2767c41908261442766c03508360aca765c08100fa0062764c28109ba039c1144dff826237fa763cad109093b160748eb09d87062c1348ec18236052275fc11b07963af418986a10d461c5438585f70d2a05240ab835a8bfb196c2fe4ebd8246148418983929d7714a41314eb986de236275ac36f105d2b4622e845b07f5089614080e704491bee37e86fa959f2c7455f814115a12aae75a8acf028a051c5554acf959e050455e4eb7882610ca75acacb1566050c58d4ead89523ab2759c59b0aa53ac61e984e3055a0da2757c199070a0442756c0c1065d2f8e08e831307212d5e5f18b57028231e2132c27f04c93aae0b4817302193aa6198832b01da0dfc1b44ea78876013c1f981cf0d761876326861c9d4b05c40bf810c9d4702dc1984ea1840e006474fc13104cd3a7601781ba9d370f441e9832a9d33106420a858883ef068c0fb4e97816e0cba74ace951b120afc19c8d909d2b0d0c19e8145057e361a749c43b034238ca748c59f05213a3e2038027084e010c746c6c50b931abc2e44e8b81ce08aa5d7cbaf17720bac5e24e89882606da70dc27d032e0a4230fce1b0c3d3a1e03881d684cf09fc1334e8584fe14a41334e839cfa3a02233c46708c60fea1bac35106e93a060d0804f03a10f7e2d383de9cff10ec0d0804f1cc6074473ece170b9d39ee2bb856d0a2d39e62c785489cef03a41b34e15852a10f470a8e709ceb05a40b9810e9ce709fc24d849f04c539c60d0805503a139be0b48173022917c635785f09cdb120c24085888be719342f9453587ea0fdc29a4e038836380a0d8c57d0af206c40ee4e6b84fa16a40ce82909cd316a41ee4e6788ae09ec03881d49ccb16441454e63809e38e2730c4010a82113272fc62b0bd139761ea83d30565395e2d48e569cb70d140664e5980aa073a315c7030c55395e1e7819d07bd045e0ca807b0139044e089816b022d39560608332843b09e410e4e538342068c64e4e518e2a187a727c16f030202722fcc70b0bf139360cb8e4b81d204520b1c4d102c5392623e8e1b0ce5391e292852307f5391622b847c9c87115c0d381d686030f54042830082c709e40d3845703ae058c10f415587a209fc299858882a7054c0b481549c670fcc719844c9c83102c01582a48b871c142e14519804e010a28ac5190ade145271fc53f08e60f8a71ec5270aa138ee29f844c9c73006c04880669c6f11cc20384491c6b0fcc719c6c90e061aca718c53f068e12f2717c439089138b621d84488d9b1bdc3664e2b8a8212f2714c4e701e608a2713c0fd01ea0612712c33f014a033a711c4e701e60d9a2f7c6d50bdd19a633487030b9d38860a1806c889f0f3c1ef422188260884225c03303750f8e22783e30895387e6178213182102ce2988262816302cc05881849c3b18ac38186ea860311a4180455987aa11a418245578aae15b42ac4e0f87aa0c02332c6af0cc9184e70786129c371c5436b465d8e0619a22d7c5af0cb9386632e87030d79385e38186128d7f197c33546898876385a31ec0e9030916fe2df863c8b6f16dc3444007800e000420382a28b6716cc35f462f8b6e18ba32fc5b30cbd385e364844c9c2b0b3c709c5bb0c35384622686691c1f1c0c364466f856e2e9a2ddc5bb0cdd182638186088c5b18b430bc6f70c2d383620484268bbf1b742ef4e0b81da03c400c40eb81de03ac00c4e0981ca038c00c4e078a4e04ac1d04e0580e20262701c035037538061e882d506010a3613a828c9bff15d42b682669bfb15d42b6812904c937ee0188033030937e64a4836f126d) (ReplayFast.packedGroup 6 0x17bc0664fcb8d9e0f8a345c68b0c613f262bf848486e313c41b84e25828238927e3c52707393f16048806c80c700240314fc380a2019a7e0c4391f7f11cc2244fbd80a210e41674fbb880e3ee601382a29f1f101c7c74fb79c56050437985f11c493d1e2048f469f6b101c2134fb381d20d92708c051087238441674fb1826209827d7c28b0e0214027d6cef10b9a193a791c18b1e450c86056849506413eae05180c89f5300340fc4fa78be20322380c6590e013e9636a86ce9f4707e431985fe9f4318ac3214f9f8b2a14043808659051d3e761fc84c6912f09b444b4f9b8dd612da7ccc43b089a09b40d84e2b867e122c7154f97850609f40f546f788761bda7c7c0271f1d3e562038f9388e610927c8c0411d1a10927c7c2eb05451e8e12887a29f1b101c2124f8b8d7e0b3a7b4c28304fa393c24281ea93cb3dd430d85d71eed05de4f285870aea12140bb8f69050609f472781ea9f1312741974f878cca17d27c2c43d1c2a06c27c1c0ad0b5921fe118887e9f03013c0334f7f804e17040214f2d9e5a109a7bec43b0c0527964f281769ef710f41674f798cc63b4c382466387fe3de22dbc5b70cc53de6246897a93cb0a041418e8893c310c428749d19e4205224e6c407053d272602a843d05a1271e0288e38933f014403548ab84d209bc455497b89e20d1425d489f8daa12da3dcc49d098d1ebe06084a9040d1e8e001800503a218b40fc457d8c521b9213fc0cd1da612ea0bbc89f133e25ec2be827f0aea05bc0bb89e113a205344e381410f5e1e8c4e68213041227942a989c90a8209443dc47af93a227842be827f0aea09f43d78251139208344f285530a821f123d1c9d10afa09fc2ba87a304621e44128826b13923de43ce47a393a215f413f857505021e8c128826b13921eb47bcc20d0aa5227e2be827f0aea0a0413e82150422082c4f289cd139227444f08553138e15041288869102208c444f4f77809e01aa7bac2511ee710ec7404f71880e3dbe01382a49edb1254056831e9ed7123425d4f6985020a0c7b3c02f03693d9613b851d0d6d3d8e32c86e4894f0c9c1b544a3894e128a7b0c51d0a950f6e0cc80e907b615bc1b44f5f826a14cc1d04e8b80ee01e400c46b19d160a3a12ec11b0a3a09720cec19d0d613d7626a80df043d3d6e075801903fa08a27acc3ad075624ba7abcf571aba13d46fb4f5789e213ec6b04b49828a051c5a44e65884239927aac4cf0a013d4e05f80bb03093d46123810c825304a41334f4f82560b6c1d14f4d929e1e2418389109e9711a404283029db701fc76d4f3f81be3cfa7a4c6410ca10e5629083949e8f00940d54f458a36152a7a1c0f306d13d0607483689e7f135410e4f3d85ba04cc1d14f3985aa3ce233cc5e70cf13cee06f84d50dc13ce62b6857107463cde0ba8e0e8c4319043104f35804a10247024f3381d21c6a798c11d07253cbe0ba83a29e5b16cc3024f1384fe3c4a795c13504cd3b862938ee09e53193408e851b02ce0d4c1c94f2785560bfa792c0e702213c8e146814b1e4317ec32b4edf8b3a3b7a12fc5a91c61049e08d825e824b0494093801884bf09b412f4f1f893a3a5a33ac6a30ce93c762b785770aa93c6e2268f198bb21b4a78bc153042a155a78ac4df0b113c4e29682650947128c2c44f118b7617d2787c53104cd3c3629383b70aa93bc61378ef09e1715fc0ee425f8a3a097a31ec3d30c793c26146854b1e0f1b9c3284f058b661b2a781c2c705e53c060bd810c9dff03ac1154efd8a660e9277dc0e704513be62fe8710872b048c1ca4ef782da05ec0874ef5805e06e2779c41303713bc62c8828c9ddf169c7184eed82560e8a775c45505e53ba60ba809c9dcf06641ec4ee5823a0eb4771c51b07293b8616a83a29dbf0efc76ec19907b93b6e16c805c9d7f0b54180455f826a14cc1d1447f854e0c0c2bf836888f311fc2af84789d7b062c753c59705193a2e2f086569d0f047428d8e6986260e4a732c45508f9396e22c81d68bc702642f1847c9cb3146c1c94e3b82f60452718c3851c4306642274e158c3a17fa702c5b90be91b860b386ba8bc7178c3704be388be0c0a38fc6d507e51c7622f84848e370a9c1b4471980e6026238bc5490802152a38ac3ab1d7d1c4e0d08ea68e170a047454163846a058a384c3c917c51c1600e8e5a8e07007c71046fd880238c237bc4011c751bc61e48ebc8dd3015470a46dd84f63a1a131c28304c51ac61e78e688d5f09d473246a9887a39620f9c1a303e50a3e13a828e83ab09ec0ea41d1834207420e7c1a1039d0b4e14a82d28cb70634702429f85260a7a152c2930549087e13c821e8357067c0d541d784f6075a167c295059d07e60d181f883eb068c0fa428b84ea0a2a144c27505110c7e14b831e85430a4c15042a385260a8a18ec29706390e461e48390872b0f241ca42f3879a0bca1c7c3c9071d179e32d85e68cb3196c32c46298cb618a22f1c65b0bc5059e3588166815f1ac405746918d621a422fdc6b10bf519de35886768c9b1ac435445e18d621782008c64d0021192e326864a8bb319342ec45cb8c9a172a319c64d0c6516e635785b88d031abc34045d78d5e175a345c6af0d151b6e36e86da8c4b1b74312460f8dba183a35ac6fd0d691a3e37e868e8d2f1bf434b46078e16181a2dec70b0b79015e38580568dcf)) (q (ReplayFast.packedGroup 6 0x29da25dca7906722a120c1c7e306aa031435c8183067e256c53c84bb13b9256e062857b0ae60f3c0b8817907a205343b8c5530789060e2c281830ae605c41ea841f12ea2a74173899d013a295c554848514ea024417584730ee11ae60628347067a279c54084bb9d360fdc4e78ea486ab0d541fe895a86ab107c25d835512c225344ea80c51d4a084c35c833f135a3a6c1fb89ce92c30d5420f894d0976258400e80c51d4a283c10982090d7226844db8e5e86ab107c4a683550d7212ec3f1c0c504263a921aac355135a12ec4b0841f129a00744ad89791f6e1f8a4adc3d307aa256a3f1c3d307aa26e225dc2b9141e0ae425d841f12f20c5c00f8141041a268451f89e513d112ee15c86b9097625f420f894d04122684051848d141e042c3f186630dd618ac0fc89b784a227a225dc41f129a031435c83ff045e13cc10b8fed135a0a5c245833f09761bac4bf89e912be28fa4d1c33f097526861e983d5136d25fe2038409083e268c4bf87e3021625844a6801d080e10244e586b9080625fc3f182b513aa268c50789cf135a268436885f11c4a25e24e7c3d307a20cb400a823f037526864e5840708121ae44bf87e307ce0ad45078e61134125fe20f894d080e10241b689a3080603140bf8171021e08fc15c897e9397084c4d149b9941e3b344e949a3880e102420f89a3062e25e24dbc9f91d9a272a4d1c17f02e2268c0628110935b0f4c1ea89d71d9a28ba4d1c41f129a0afc0628ea492ff3a744ea4963818a25324b0c3d307aa258c766896092fb0f4c1ea8a091d9a273a4bcc3d307aa25f24a6c31712f208444bf899900a615cc2c082150a2225342398986929b08544ce805309e616142b984851fb6262c1e983d1129a2514189893092bf06841fe8f7c8f0302b424a8fa28bcb051c0354317862e0b9c2f289db1372268c4d689bb0f02271437b86d1057e175c4da8e6312bd1e0602989ad0bca276c4dc8585030615cc0b88fd9136e0afc24289b512be027423980910f01276e2f289ad062e014c2bd85730b020db44ed89c50a1e13c417389bb0aa214fc1a0893493b70c5c17385e513b63f644db49db8bca26ec19a89ad0bca014c2c28573079e12144da8473125526fe1d689228bcb26b42f283169363122c71945e5842a3f6c02985850af615cc1e7817905ce1544242820b04ce276c4df81a10876179450b89fd0a82094445b45e587fa0a5c24589b11cc215043678e330daa179419d84bc936328544d88a1a93b727dc5408a27140e12544e0c0ad0f0926fe4f789f313da26c629f833b08e624ca4d6c31713820b9c54c89f50af615cc1e78179042a2aa42a8820b04ce288c50182510a8622da4d0c3d307aa1024203895a8f030f4c1e8878087d70bac1f549958bb2019a4b7c3fd14ea1ae47e0890985d61b2432e8fbc862f0ba448483168f0b09447ea47818ef21e14189878092b728fc76689e2921308542bd8573079e0f4418dc55301ae0f1218bc9b106360a54029895b0b0a15cc1e983d107aa26d417589c1090a0ff421c84731f7a1cbc48489010cd619742dd85b30d9217d447b8423088a121c18b84af09d214dc74d84c718950c6e4d88053135a25bc4e083d507a63b344d082b912be00940e1801b06aa26dc0cf8051052a256c1fe843906361af47c989b4863716b418d860292df26b415c895f00a616140c1857302e20f444da809d1382121404884730f09256e1e983d50812101c4d08ecd135919e61e7892c85e719e417947e387a60f544ed8ecd14651ae61e983d513ce3b3452145e587a60f54204840713ba3b3451b450d84a206c2281c6fb0d710fae015840b05450d561e983d1065a3a6c00a83f71cb90a762da80938cda3ef2029c5850ae61214534809314fa3f8402983130fc629440c183cf02e20f5447a892b05d60c1c51d877705720272029c09314fa014c55287e314a20f3c1e883d5053a0cdc54482b5147629a41758906853b0f441e7892281271f8c52883d307a20cb474d801507ee397451d80931fde2a843f18ff514a1024e1e883d3065a005474d83f71cba28ec0298aa51fb626fc72a8a01014612340d18aa108021f8c5288439052a3f842dd866d0bea0a744ca8051003e16d2029cfe5095a1f8c52882951fc2256c2c28573079e0f1c1ea8a9515120afc4b78215137e3a94052801d045e143415a8a69090a28ec1ab835505d6009c7fb86710cd6172c32f803f0546021c049808d07d63d34008850300a61bec2f24ff7952a2a2453487e314a20ad451d82eb15423fd67de8994952b3f840bf817106da0d4451d82b9042a043a3f1c3d307a21f8c53e83d5152a0b9400b832c952b1f8c53e83f91d351f8e3f1899494430f3c49747e382e205e4173815115420b9c54a8ff51fc20f445108545028e1f6c18987e29feb0b9c7f9c57b0ae615527f8c53f0fb53fbe1758a689fdb0f4c1e88e549fd73b4c25e4fe982e205e40a84fe18b0a15cc2428fe114d13f9e2c2857309093f967ec8a7c9fc7174c2e24fe183060f3c1e9817107aa23fc49f83070efe012c04e4fdf9e0e15227eec0b706653f6e1e983d11fad3f6624e8e9a9faf02dc196497d93023b344be4f2b8a663caa784c5910a363c2272fc0a3091a033472f81f89dd305a4774497b87fe25ea7eac1f90c5a3dca7e9c14100d63f460678fcf8bde17527e6c33f014a) (q (ReplayFast.packedGroup 6 0x28961c28ee68e3b28947738a25079a0f241e5871d12730dec47e471d954e0af45518473144a0f241e5837b0e3a24e2512caa715360f341e483cb126e241c49182d920b20af45518473128e117c242859b129615145125059951e0cd453f80b713963a8a82bc5a707ad1c762d3871ca0ab0adc4b990539482009c150505189f610aa1e1c3c30aad413e1cc8331065a137c7a0504d88720b42020c01b00813ede15b82e71f6d412e1c08044a03f150420084469bf7068480f41bd9bf606f2824c4e306d1411e25284a10b11411626f8589094a0daa821c4130375410624d84990b11151e28d83a90a8d40fe4a1826b115d396e13280c30a6614b419544d980ea396a26bc459034e1b72126c4d909ae0fea124c197049a0a420c8c5a504920642358c18d0d6140f6153871b207705ec18146699f8619a47de46b18d62026281cc42f1c8d40de1538f4a808f0f8c78c8002808b136c1b44001808e00040224f0b8b460e0c1eb461f8782187a116cf0b0459064e1e08192a06b0634146461f81ae054a23dc45708f6187c0eb457d879a09ec22c857d03ad40ce073810ca06312741954a5194a20a3a817c5790ada12127dfc42d1c8d3a460cb8e90870f06641c380d18b46113a065c0d1000a032a7d1c26b0f213e563dd889504da2322770c793104209b440347ed84d61fb23d9c7b31f7d38ae2008e2a9407007c5014e438b263e8a291c5231f292a862708ee08e0313843804a778a4e390a273c4e71541106e20d8a76894f03b425349e38a5e278a794c3c91e510bce1e682f29e2f0f0c78b502d87fa3c6a0e5c1cb205718343295029854e26da813c421125940960179014a0471e9c0d3879ea043176436983e28fff08cc3ff5019a03208c411b888c882b10540db501f887a3854354501d8f9a09a4451500fa01e207264ac4390876328a56bcaeb03822b5a556cabf03822ab2570cc95166e07045704c95838a06fc64a501b9cc639f44e74c6b98d6070c699501991ce08d4437501790362004119883c9ef701547bd4de186720d0c6f04c47868a0d0419b8c46a02b10540dc4137877204da809c00b007d404624584bca01f20341348798a00f09a4803480390062102645c81b0f2e09a44054c6d98da07140df8c8a98db352c0e18c6ca01b352c63681c31609402e70481149907009c0128c829fab12a47ea4f1b8876013c78d80669d4f05247908ea6a0130dfc725500782363c8a7a9cf530659401649f8f3f1115400e2cb828e9f27133c7c95001898a144245bc16b02f602721acc4cf06b11ece45b826b04de1eca45bc8b704d21fa27ffc51b023a0eb41c948bb8af215c42a984c308cd1fbe3f7826b04de1eda3f7c7ef04d222ea7fec37b089d3fee39b876c9ff305cc0bd805d1c111906320825c9fef00ac0d547378e6e1ce413687589d633ac41fd473784d609bc39b4ff586f604427f7cd4b09e2353a7f2cd471b9e13cc6e54fe18af23e545684f3386fe3cca7eac0c106613df60fd8f7d04c9397e2bc857f1cbd3f160fd8fb09f8316541454fbf8f7e226413688e89f6f01ec17f4fa38b2a2392534c59514d1221e26784d1110d3e8647687c104da226a7cac4c31d653e4e26888849f1b23647ae886e9f0b0dfc7a04ed59c123b5400c4f7d82e608a2778c6990cad3b5606a810c8e0308fc76a46af831609bc35787011de13d4608c82649e9f3e8413840ef8452089c07781b89cab0ebc72a478183461e027a3c1fb04c93d0e7b2851d04da3c4638385489df30f2c4f6851b0d461b8a206c40d086525d623289749de3163425985009ddb12a41fd4ee183fe08a276ac1ff1df5048e290812307253aa670583689d1b09ac28e8e8789661522738c3b9074532061b48c8106c5397e1d2817306d5397628d811d1cab152477c81489c870ef47764e2581be0d6a703cbc109e62f12640c0ed066116c62e185b080db009c0368f8c989715142a08d5a954b04d40968330954303cc1154a9582d6113a548c18b04de1aba544c6a30ca1200e40e8233100529f61dc855094ef00d40dc4a69851629463808504947f0dec7a0406d9d1a0102034c4f31bdd000e036800300d128ee2818504945f123405181f8944f033c006806a9447028c4ad4781852e1e0250bc2951f09285674d8ea89397137c4e54a0f809e1792504c3fd1f25280e2008fb69403006c7e249f987fa3efa4fbc3fd1f2927d61fe8fc093df065c7a849ed87563a1a384c3ab0e1127a613d8e4293cf070c7a344a789be129a12ec26d04b9278e1dd8f4e93bb062c77849db87723b82354c1a10d51275e2cf8e7093ab0f4470349d3880e102464049cf809e10ec0e749cb9c160064157836893730b6403f82fe936f139c7a149ad82560e820c9c19307b1268612081b692fb0f2c4a0497990c601c43c4497588c20fea1eec3b505aa3ce41ee816902da0e8c2bc8e0e92df01cc183845505e9258624f84c683230644148495b891a07da48ac47305d60d4448047e386a23db2397c24302211ae60a187d486ab028c2468ed50cc5060e0c182bf018a0d5425dc17f02e2084c08843558b0a060c2b9841f057e12ec24282e706aa0a4c4bf858107aa143c35c83ff068a292c4c78a61151a0bac23984391f7a2454257872f1e211ae652b899d12de2aa225dc4bb1fb21ae454e834515091ae61a38343152112ee25d8343067a) (ReplayFast.packedGroup 6 0xd8417c42b1863a06041e382a105f641040ba82d513b60bf4158836b09b614bc2c4436b898e0a8217dc31d02f615fc17d8369070215fc18e817b05f60dac150849d02ea276c263431d86fe0c721b8c16b02990c76150831d0afe25d4194c49d1ced0c761538302861712744ba42a185420e0c7738371076a0a82171c5710ade40f2169c3f7056228f2165c3b507ad0a86150837107060f2c16582d3063a0f2c171891a85a70f2c1c182a106160b2c34182d306520adc4b8891a86530f2c162831d854e246a169c3cd07960ae41608f4b147229ec18e86870cbe0a7c72084031dea277a165c38306161a0c16582d305822a4a165c68307060dc415082d505960c2c35f8911056e0bf417f807f01060a841b8897506520062488ca87068a26f235fc2d5016e1afc1cf82ab003214ac79e46bf816e0f2c1dc86bf065e250c25084b312fa092c28a8513056e15c417e46bf854e0c8e799857f05f90b8e1918a3c85a71a0c1c1837105420b5418583cb073a0b4c35f833714f60b8c4b346bf85420e0c18583cb150e25a4171c2b71f6e02444b8877e85a7262419b898c85970a841b882a908ca0b5417e42a1951625b415b83cd07060f2c53482e3059628c44b48a49004e0a84330866d05a627c2165c3cd06e21a0c1c18a6911ea25b41a082cb12ba24444b542cb879a0c2c1c18371079623fc17188f50d060d141a0852b152e0c8c1fd843512da0adc1e486bf149a28d401382a10cc219b416546bf879a0f2c1b8868307060b8c534896d056e24444bb89ab135e266c01386bf054124461e683b91222244a4b6c3cd061629a4171896d149e264c54f8091003619a254bc3a502e60d9415b8a93950e0cdc53d42e3879a0b8c47a4a83825e0062171ca69079a0f2c47f837107060c2c3418a83150e0b1419b82af055a0b8c53d4a83879a0f2c47f837115060c8c5458a8f85b60fea545c3cb079a3b1447f4a83856e0f341e588ff07063eca171c32506460fec171801894ef092c0894911874e03141e688f5079623fc0b0815b09662444218890f01ae092c3e68e4d118609bc7534a698d060c2c1c18371079a0f2c47f82b905822a1c47a834115260ee448980e9209612cc4884a3d92ea0bf418182e102f641241fd42f982ea0be41d2497186ca0d8c0bd857f06050f7e0cc83de8cd73c84145437187920f2c4b883710cd625c41e583c906e21a0c71885a3127612cc48c4371870625c43418a3d054e29a41c3837094d30e0c4b88a538b3a388251ec19901a2113c2b785710b3a0da481d8370932f0aa4232830286e30f341e4837111e525c61c183c9079a241c54d83cb126e26e4705871ba0921c6c2bf84df05fa0b5e16b83fa87070f241e5838507060dfc49b490b85fa0bfc2bf855f82f60daa1c1c3830abe242c15a82fd05fe15e40ba83a49217157c1c182b505fa0e0c2af82b512160ee41cf490b8abe25c41c286830796265c4a184b3071225f21cfc2fd05fe15e4797439d873a0e7c2bc8f368abf0f341c283cb11fe1a0c4b8855f122612cc4854a29826a3bf22afc38507060c2c1dc83cd14ee0f2c47f836d0ad2056c2af83811222275c461901d14d208dc41149cd8792248a4b8c383070a25c41e683c911ea248c153835f1cbe265e191897492e30e14486c3cb12350dc61e683c906e10d7e17e8e0f06be0ac40ba867f874a14ae295852f8a5e0fea1c1c3cd07960dfc1c182d505ce243448188ff0d0619fc48284b311e124361e583cd070e23fa485c37d122119fe2ce8e3c87070e0c1bd83c912460f24341867f129212cc4a5869f85ce155a33fc38107070f2c1e48683070624ec48c83c9079624dc259866b9dbe24f21c1c3c907960e0c49b42f78afe0bdc1b5440f881e137c1fd4371921612cc486430b86160ad4335430b861611cc33f8683079a0c2433d867d0b5e1b2c4e68371146919fe1858473151e1a7c1858473079a2734330867f06111a7e1738a288cd71a0c185847307fe0f3433584f1061219f434086cb0d8a108c1f384488cd71a0c1858473079a2a3c1848a490cfa0b9c3658a8306e314fc1f1430b932e0dc454582bf12e20f34048830b0cf616bc4e682b514790dc634183cd06e20d0454b82e7132e294c4cd866b0cbe19f44e6830b154e28f21b8c683079a0dc434d869f0b5e19fc4e6830b147a265c553c091057225c2551c5a307ad25764b4834512b90b4e1e683c900aa10f41694a9b879a0f241e58937054e241a547c3cd154629561848a418cfa19aa4e1c5a109090dc61e5837093370f341e4905487630f241d8431d87920f2c245831c876314fc1d849738122010238ec6850d351a0e38e89c3079a0f245208973151e19ec341865d0bb2266c0488a9b20aa295254dc2e70e062a6a551c3cd079210e41654a8f951e2a9c5514a8f948225cc1e690530cc219fc547830aa0a729044b983cd0796414a520d05920b619ec2d789cd057229024e6c3cd0796273282dcaa720b30b045514aa7879a0c242398aa6a0ab0144166471d8e3a2a9a547c09113351c765478aa30e3a29541e683c9079610e4165866b0cbe0b0482a5053856e414a547c71d14aa0f341e48aa708720b2c32e86c913e91c76173871c94ff02dc00c471d95360f341e5871d05ba0b6c16a8a2511ea23fc7059059151e0cd453f83231d6141661e583cd11fe041c08281012011)))) (q (q (ReplayFast.packedGroup 6 0x15bc54a462d982e082c67241f9815a09440fc862d0361181672b83c48bcb15dc2b685128bc7102c7fb45a98aee154a2d2c59300e60c1c22a84210bc5168e0b48290862b036c18a835a8ad303a41bf83648acb09b47b0456188be0bf22acc0850ab1157e26e82271d9e03ba2aac51b13da163425986a11e2109161228f248a5f09ac7b045178ada12aa285cfa10a161ed413788b88a1709a43f644db8d9a0f8a24cc57f0ae2145a034c0691bd501f6141807d00b60612193c68b03f103b615680ed064d11fe24681f8864f0d9c19383fa889f1d1c119874487b3365c10a8c2887af09447d481d0878f039c22543bd891a002a1dbc19720650e7601382970b5e16b418c8f708707009c203829700360ff40d0804f087618142fa865f0b720c547b84381a08e0cc21b5c701047e3b24263821686c315dc76c435f86de1412194c2691d790c962268613036109262d28248863b01442f2427f8cae19dc183845500e63c0c174415987a63c5204dc48b014a09fa04ac09502b2026a17dc16f02fa043a17cc591023a0eb479141f5891a09440fa42f7898a1452170c4b310e90b4e1fa84328543359c6be82eb1ae507de4db841b09cd06f626e8228824b04940a641ab803e0504035418188761132005c4090436070421386bd0c1218ac0d5800b03ed05460a8894d00a6299454c8a1b13e626440a0843b003e27e40b0cf191eed054615e8a8502a215cc2bd85551436264454c89f30876013c0d082b7146e0f3c1e981811286150454e8fd9042a29e44dd8339003e05820c0c29305360d4453c8fd9153a060420085411c6505460b8817902a2286c4c883cf07aa06f44dd81410f9906f615b8a370ae60f4c2c083d5042a0af47ed8211153a2a1453c8a0d0a260d4427a8902833b068402785ac82c305847e98a1a819b3f3c066419b8582014a0b0c0a5014605820c0c48d091605864ff8fed14f1056e09780c282ab0eac798410389b60d8a068c6a30d2901ee1e6815500f60f240688103079624e20aac10301a20dec08183b500f606741e583cd117e23c476f861f120a1f2413783af1431034608182a101a20ed40ad83d907ae05a42d187b902a90346150816107920f3403d8103079623f41df8199089e03442b78329098d0586773810282b716741db83d682ab0e842b683d68207066c15b83cd00f623d41e588ff037a0df426d83c9120e066c156852b055e06043e682a1095a15940b0815b0ac20b4c062810302661314125820f122639340aa4103818a23d43e684ad020604cc28b84c5041e16940aa891285a706f40cd82b907960f3403d88ff06fa29da0dec19b07960f3403d88ff055e0f24483813303790ac61bf8e76837b0f3403d83c9120e0f2c47f819b055a14ac15782a1037a0e8417383a4837b127419284c700320ee479e413382662a0a0cdc07b079a0f2c47f82a1033612647c2419b80f60f341e588ff0792241c150819b01d23e14022856f098e15dc1dc855483370f2c1e6837f11fd060603d83cd0792241c1dd82a100f60f341e48907079623fc15889e31d8a0fea095c20d04c901ee03d819b05c604aa0aace5504ca1eca095c19b030204ac03d85710ada0a8479c82d50a9e383c0aa84c702da05ec78f850b0221066e0c0812b00f60a842848f390a9e131a0c0c07b030201ec1e483cb033624da0c0c59d030213a4095836a830301ec0c0819b8ade3cca0c0c3c9079624dc2d1893a82c7066c1ec412b80f60a84256849f02c604ac2d1859d0b5206041b6837b0ade15a41e4815b0ac20f2c49e88d7127606f47d783cb07920b4c46b418180f604ac2d4859d0b46058c150849f0ade12b42b283c902b615841e58181127a235c49d8ee7074e06f40c882d3845e08cc77d8882837b0f241e5826f04d61f746fe88ac832315247838fc0830301ec150849d0ade39da095c163079201ec2b78571054212741e58937054e04aa0b1c2a1093a01ec2b8856d05aa055617e82f91c1d04ae2af830280f70a840b18181093a01ec153890a80f704ac03d83c912460a840c0849d02c604ac03d815501d20bda0aac499093e0f1c820815512aa255c453825112b106060b18191030225d416a835e8303058c0c883c712ea0b4c51e852b07f60b84707818105f616220c8c12b00f627320b1c12b00f62432095c12b00f60f241e583dd123104ae1bd844f02d605b423f407b9c6201ec27481bd054204ac0b181908563126c24e89ac83230f2c1e4893705aa1ee41ce4163874e01ec27482a1025606f41e58943079224dc2568565098e126c24e82d51d7e0eec1d28a2910ba1f7c0ba88af1c0209b449f8e790e1a1c1c38086371ca222140b1882e82570f241e581bd126e0ee41e483cb126e149c2aa407b9c620f2c0de812b0fbe25f415084c50496250c03d826f1c36236203dc1bd1c6225f41e5812b0fbe0a842628943075e13044ba824b079224dc25685650ac21524388865905aa383c0b6807b05221dfc81a88d8825738c40de83cb12fa0f2449b82a1095a15940ad8561031e04ac4a1819111b20ac418e814f8e221964146412b825627541de8f1f029d0c762a483a705aa0ba2158c3cb079224dc795903e837b0c740bd82a7037a0db438d41bd87920c741588361054e021442f818102da05d41e3837f1d8a26dc0de888913b2069c41a4361863a05b47fe42fb8aee) (q (ReplayFast.packedGroup 6 0x3b425345318a6214b45184a679016147441f4a658b261412524c58d12a124e6132852d1491248e7ac89391245298e2bf85710a2529862c1817d06d1297e21f840e94b715dc21f84e494b30b647074a57927a20f2527c573036929360728036949708fc77d44e3804e101c702415982b2138c1fd488389e6220a524c53107f5291e6ed84f31bad01a67ab806889cb139427083fa948b14ac1d1c1330745290e0b6817b0cf2043246bc8d71486368427a8d92948713cc27d8d96829b063c0a64a3d9fd6033a51cc0f702020612519ce071711235e69b8d3309e234ba1dec4f307fe0ef238dc71b0aee235a516c293052a358a513c59b1f7e154a510c5990aa5281e100801893f7042407c8184938b00942048f90936b3a0c7c0499d82ea05ec061499985be01724c7c5990aa3391c2a8498b803e17c42eb8a26930f15142a18dda9307191c2ea49819c160d9202cc05b00b20f424bfc48d1c6506767c0819d0b9d25ee00f8fd10005258e2a283e2864b10ec192494d9b86342c6638d7d03f236ca0e5c1a70b2208c40e5828e922b10e414a8401091638d471740cd803e03347e1490185d619a23b8c13305ba0172098c1310e3f04b400c470f82da3c02140c28101ce0612386cf2b1fa919e606a8eca8cd72c840488d848b13103c754423d83f608f20c1c3af030516160cc80e91fe91606233857b9d9607722b9c03300620612287c027038a25a2283c3ff1c19139e2738eac80a7014c283407d80a601f21c0c053070112ee0298f528947014c82243d580a6411a1e9c05320810f460298e26879f014c736432d80a6128a18dc0531e250c5e0298e988163014c058419b80a616220c2c0530309060e2c68e8682ff062c134866b1d8505e61268512801b0034002806682e30f9c167415188e638b2029c3cf02e20ae4386815105ce0c5c0298a33151a263c52582eb1f7a1974364843902e227e40cd405382e20b040bf8183066e0f3c0bc85730b02014c28784f10cf1060e0bf83170e1a05441738171057205e42c2857307a60f545218aa914ae0d4417582c100a61214239890082ff0c5c386815105ce05c415c81790636290c554899d14ae2a0414982eb00a23f6c7f68fbd02fe271450382c1065a19c400f81a300a60044015818286370f3c0bc81710ae616041608053129a143c27883450cf10c5e386815105ce0f3c0bc8a7514de291c530840108720c6c18b8a5a879f0afc0b8431b82f229d40b882b9145a0d4419b819b06da05e453a857307a6160420f84f10a1e247a18bc171057228b41498fdb1fda0afc4da870f13f6298416081a300a625fc38f897a8587102c301417f879e0f5447a409387d60bac049866082f305c4386815105823f6415f82b905ce014c7f38179062e031425d417987a60f544c789991306261c4c58915130105c60b8870d02a215ec2b983cf07a20c6c0bc81718ee2014c5108171042a0b0a0b8ca2102fe05c408a47719442107c4b18ea482f305c40bc814d0ee128860b8821102f2053410987718e1a05442bd8573079e0f443b845b786a226fc2db8f6c93fb0fd477a49bf86a239024c8c251137921fe11b887e915f28e447a470d8e1a0e9c7f9470d8e1a26444578a2093230f3c1e8893913220ea43f4499187a20f3c49c87e0915f1c341e787d5079e0f444df42c382fe05c4161810c865b0f4c1e8809f014a0cb4540470f890e122c2468e9b13f91c361d38fe888c315fc2b8846508c228dc28945a38e1e19343868697115d08f611e85a31efa08a42b6899094730c1c4954a3789820fea441cf71038a220a51ac52714f928661d68a188d13272432e8688821f38240874a31885e0fea299c1350a663d7c75682649457063c755814c9453020c00c422d835a08b250dc23f1e49286608e8e5915122a4250bc3070e9125567c382a2885700dc00c44298afe15c428840d381a625521f0c42b07c210a24b4c01d00850e3e4b4888881a30d64068838e85c70b8c7184a1387fa101c4fc8a0d9e0a108a4b5c59112d52576137895c8a5f16442974a0b8a4e39c21dbc243076d26ce03d89b292cb01ec4b249ff80f6299a4f9c07b14c527c603d8a0a930b01ec4c249eb80f629b24f1c07b1489278603d8a5893bf01ec53949d980f628aa4eac07b14bd27461d68e5c939b164474649bd8342285a4ddc3451bc126be2ce8f0c935b074c0f549ab80f627aa4cdc07b1425264e26786b6932305ac148498d884211f24c4c0e9209525f62cd848492ef0634801497187561bc24b6c17b03b925ae135903492d303443784967876a3b724aec3ad0a91256623181dc92af16543584955832a252e745809c8b4715dc2b785a304c914262d084311d8d141e28385090b1124f675a8826927716447ef828892730eac1d7894a92232e6c6bf8143184924360c581890ecd2416774814c920716844f0488989aa222247ec267040d235e2cc9000917309d408e8fac915f0c4c1ad815d1cb122b67f1803e914f134411985008b6316c4021488986263892441ce191f69217e1368ec08243048472c485d84c23b640b4856d05210be613782f883f312540fc47ed831e1f760a6871d82e604421bac37506a202b424a871d063d1d1632790028e37166426285528d7f274481a469584ea3ca432b89dc8d17062c08e81488a93146c2c885488d073d2412e465f86ca) (ReplayFast.packedGroup 6 0xbfc102807e915f22bc3bb496d88d2219e1558a58845707fc272822b08ce25b2155c2ab1d9d1d4643388a30ea116061b48147028a2d02101c2030b0134f60278f771cfa073a61ecca51a7a34ac6a281f919c524464888c3c89c315c41484369982234c40a18b8286670da419940ef87ee13840774f0d809204922c1c56f0b0535067f28fef09ea13ec6ec4d3f9a8234fa783c237046a1d4a3afc0e71d5d1cde7fd87370ebe09a43a04f039966335c6b84465973e024458d42a98552119417e4f019afe3bfc434466b8cd62e9277fcd7d1b0213c46c2486390c6253a77ecdd509e23742770c43d13693a96180841b1d492a9e1ff8aa69d830ce41a28d8e9bbb309419c8d7a8cbf197c1b149119d822442626cc4d1bd20cfc6ee4981816e260276ecdc91b9e0cec6e14ecf80fe0c0a763c1330cfd296600c807f14b1103e2078f4084cb14c413246798cf23bda760c145028e2d1a75ac6450ddd00de01b80189d67050c0a38c2a8f07323c6ec81c316590ea63bb878b07521e0a434c92d0fce0ebc4a947ad90d221d413487ac9d5313c425b4ea7894a201a752c2ff05fa020c80a4a29853225ba487c307118513564a7890f1116135452481a70af901fe03f8a289d4313c467a494589e2112a448c5710839221e061894a89ab221c44884d512893a7e1c58cd69d371d843be826f0e7524ee135893a9d3322d447382690fcd3a360a08bd29d1712cc3e14e87860e23224f4c5d713d12a962bd81ea8eff0f5474b45598ab207aa3adc1dd03d505662b78158894b3cac7ea8ed904c2129455247558eb61d543c1838f0efd3a0e21084789c8b10847224adf8fd20ea43f044b98a5a098423384b88b0308042c041598aee15fc0ac4809905a09b440449e99eee01ac0288cb092f31f9439e83070f99160e2bb857f0b060562042cf4b1c0602122acc0851c061562386c70d0f5d218e446886312f227a21b0c1fb06c22a1243fc1c1038a2b7a3c7c7a50f1d061643f81848f570ebc3cb47a58f4a08dc11887aa9cf310ec21c8cb09c8f391c2a940379c1200da738c2671db239b61058eaa98bf139438542e1900e225c3e18237046a0b8259cc0d714552ab680c901686370c6c5564a7789e60ffc53b4ae3989635842a18d5893872ce40e08ae2862f0c5c4e1489f913e1b3a242c59b09092b5e56b81c5037e317a732c5770839281e74f8a071db1397e7238eb28f131ddc3bf836f0f11246e19a891a885701747fc842a8f871fbc3e14d419a8213c46a1417d81d226dc82481ba82df05bc0be81149c7705b471d444f889e1d3272ec2af006d266600c899907f5021623480849cb7028c0f94085810a0772556cf0f07f512fe25f8aad038a06fc5ac4e0b89ca089a5a8c0ef1d1101167058044897f2e4455881c316a112e60ba81dc817302e4103444b897e0f9425c40459c06112c0224e5583ee06d420d81b701e2412271ec97505f9389e403850b1c4e10843e14a17a0060a3c721894e8f871f0c44e826d11dd22ae7e2871f04c1225e4558a17112e2352713c8070a1610843f74e259b2a364c2398d7c9bc735bc65d8d7914ea31fa455c8ab142d31266248de30672315a624c337068a312270dc46703b912167f084849c332544489c78b060e244a706c2dd0031382e1be89b69c0f0fd474e895898472fac5f08c2114ea308a52dc0b91d411f0e3f787c2872304741c842d785520b5a1b8c17306e1167e09983a48b3314ac1d040bd8afe296a05cc0b90179117622e841c8a23166428845278b3e149a702c43b136930f66bf8bbf028230f25e5cbcb02823132023c545028e011a61dcc3b177a05046be44ab8afe15e425589749c030fdc2194a178f621f6c13587bc91470c1c45148239076285c4114dfd92ea0c0a553c407154d37ee2728efe9bc308dc7a64d639b2e30a41a38d908f6f10843db4cd78d52384c4e4415187fa054253bc33f14ed168e1d485a287e3062c1f848a78b2a229a54ec077013914b62968a9c9493164c52442e386f20b8a0bbc1a502ed22e61e58f3a8d7f062435f4695875a1a521f8c3c91171026e19f809a873b0fc41ce412d825a396a554c5931cc915561d58554954f0a546fd4a9f838a414205fc0bf209d21fe43f886d046a234a54cc49f153106462c681908fff3a5c1d2418590561ffc40a40bd817a061254ec2031db120467e18f191c5d16862d085108f4b1f0c11a87a4901f0354088480790222a723fdc8070ff608cc40748119dc209bc1348810953b1e747d1879290e7080413044a795a2129a426c84d034e21ca1afc4cf06bd05660ac819a953312740614a978ae606e254ac5411659149e293819a9527070c26c4a9195222c740df8c7a952307140e08ada851316541444a5f8aee297a546c0d5003110a631986d2862f116c22e8a37085105de0bb831695170ffc4e24a45855a0abc522457d80ea15f2543c817071e2062542c1fb14952a0e40d883d10161e5c2ca900687a70f4c263478f8f361e3c1198792950315d42c3848494fb2fdc66e834719ad29ee2b78fc8938b070c4e24a7987ee131a53bc01d01352906175830d14823dea53ac43d00aa0bac7c583ea8163382400c80b1022129ce1758fbd14820c32537cc7d163e070c6cf4805900a2084119884494db065476a406d803601b2534c4e50451272e2728efa894f10fc1fd40ed9396))) (q (ReplayFast.packedGroup 6 0xf344e94011804e0f9402a840703420a4c1e685b9002216b430d86490d8a199c2e081b10d523dc413b851f09a626d42be84d90c4e18a4223825704a2055421184ef0b1a165424b835702ce27141394155852601540d080270b72186c0d8825104ae1aa426c86270c4600443338f7109a6147c2be85ad0b8219c43798649087a164c2c785970c9a147c13b8027079a09cc0aa835713a7059c4e2c189007d055626986b5089605541684447852601540d080270b72186c35483e50022199c7b884d30362147c2be86c5080e111c21184711b05111e14980550342009c2dc861b0d5200443338f7109a606c428f857d052601540d080270b721b4421e83e50b2616342238d82936b070c28c49a381963b4c7b547dd831e0e243ee49a190ce208a4c8c04b0eb51e0e173878292d734ac6c084f31b09252e21d8e351c5907fe6a68b891a56353c60a8a031a8906e60ff80ee8013002401081cf03a606e20f0c5770ade05dc0f049058916268a459c595046e2942262c4c50a2e1c6a443c59704ea08cc2688f6312ed0d8e2288e6082b305641b1485d82da05ec088484d8826268475b4809857a044a120c0e7116506f612081bc89732e0407a8afd0972327c482801b115a3e02020c0911cc63f8c02044b981ea2bf45c08d25004e00946808c690836074c689901b193d03d602582c11a46221c675894b020a145407a80d719f221346928b81140a327c25c8e6b10ba077c74888b31ece31a40e08a49101112e61fe81eb03a6273c70b86c9030214dc71384b9005e1c7a4a5c887042d213644382170582221c0f3846b1a4a2e0469183fd03c6327c71686c90da6385c2df8f73109a168653d85a0909b33e44438ceb01ae041407a88b30f1e346c7b3826909f631a4426823a821f024408749058122344a443c88715fa08446078cf9120a2e02480c01d120124160a0801d1a2624060488a010baa17442f785c320260322443cd250582348c67c8211181e2e0464f801f02823ddc2ec86d302a2344a407c23f0369185e02786170ba6203a439c04f0d7a1b143608e170bae203e3668f7300d609b40c0442587fa10947828e2c8f5710ec21c8cc48f4715cc82147859eea094430c864704e11496292843e8f070bf470782b9056a3bda2d4c56f0b511c367bb8f190301022e0af808b02951a0e08e8e688d0312340518a3c8b3b19644b5446188c20c0a28bd0391441074621d81d089cf1a0c4ee44d58f56209a23fc199201502ee1978e9701760442195c4e70e19088e0ba8e6483c3088c0db41958ade145a08bc11716922f2a08bcc29173a050c6c8410f88e6271203bc0d318c1012e025807681a715c42bc855280ef01dc0698077032a241207dc3350682371a03cc0e3101d01de0258077032a01e445b811480f301dc0ca8a9d00f10276294859d0aa501e6108810e80ef012c72780fb0096065404e807700f229b207dc1e5009606544a5809f06fe0e1408b8f131dd2078415a82bd01f6041c1c4836d03d2084c443823f041221cc527832b0aae36b423f87b31e26155c6d68b5318f229bc26a8c7b185636847598347204513567898dad08e6135223fc7b30f090cae0f4808705ce2ccc23f87830f66021c29b83b90656121c3408cdb0f462fdc5b48aeb198632fc00e89008f471e8c5da8bab14ea2d623d1c43b0f463c6c4c884011b7d1e8e00f87a31815264621d89b50cd209441758cfc8d03021c4c8830f88e60f8c3688681061d264657689d313222eb453a8b5a93a72c940e18c86932310f44c8801f00361e8c5634991887a0a540ce89b51906094457d478396a629bc611801f1cf21e0c4fc86d10bae3ca23c1cd751ad60bac4fe447f8f06361c23f85370f0a3a2c44b47859b0231d40e18b1488ff12346de847f1782375c3c28cca88ff12344e983ff13223c841288181085211fa790cae9038631724c8caed132236da6decb5314de360458a8cb3003640b2599cf13104e36b41dc8b329b5b2924413420194ea325a096c20102592026404879494931fdc400880b107a20fc41d879708ae134452484b31e41336e59b8dad004e336c6d68d211b7a2cdc62a81a10526028c21e805505d600740088671059d3cbe6a68c93965607146eb41378aae3aec09b4b33905e1e5c400883510160eac1c7441d874a15e420e46138c26273a43fc87f166606fc649452d816614b263ccd991636070c63c4f299f023f0c65849fd96a619a46ba4951817a292a459c22513fa29a2443cee90412221a296c52d07f5135626a88b30a3a2542793c1430765218647288e70842206a26ac4d510c139960bd80c300fd391e7df902e98c3154c7328e4695db336c63081c315d92d4e5a98ba09e4b2f0c62081411b05243e3b3890f11c92d4e55981c316a50aae00a82aa9e47386425988ae9e430ebc7a14f159cde38ec02e4f1387960f3447f47ab8f5620fa3aac7551147228c45948918ade22420d9c1b31eb51c7e1308fb10e3d07e60fc8b9c9b0f319457b81c31a1d2f1e73a814c883b066c20e852a95bf3b1c1e2492392462b7a5d9cd971b0e0cfc6144865846a21924cec1dd133a15ea0fccb7916ca2f1c0fc8bb29e230dbc3ef4e7d91f21dec18389308107020c793452784fa149a3ffc52b0ffd2556149895494bf15fc52f48b984f222e234ac18b0d2901a6117806895bf2b7c3ea42059c7a) (q (ReplayFast.packedGroup 6 0x48e1738b4d1872024402882eb02e219ec186401184960042023c543068224ba008c211001200441608ad2802300241088eb708661044619800904222f9415e8213188200441738b4d1872006c04883eb00a226543334011985a313c0578c530aae150c1a08ee7125d00261088011042602bc0048209167e060459e40118022048c17380090426084405782bf057a09641108181008e02445f840478012084c10880af0412093c0238bf48247058c0f08213042202bc00482090582150412783e30d9e1b540918bf306b62fda091c6cf0daa1b442eb8541009e06040918c0a849f093c0c08c0b08e63012127cbf108e62fda0b1c213042202bc004820902c6093a12cc211042602bc0048209049f2b1c0c08ac482c708841098211015e00240c080110426084400482e717e22fd404881628443006c1098211015e00242a08401041230140488f1b17cd07860088213042202bc0048541080208241f6848d167e113436886cf0b92175c36a81e10896088460384f118160b0415b8ac71802006c013803f01223012110c2bf05ce2b1c6048c05028e28020f0c3ed04260844057840100121504104848d167e113436885d700220b9c6048c050682051c6038a01057e2b1a008c213042202bc0048541080200440f08181044210e45628b3d089a1b442eb89c717e108861098211015e0024008818117dd07861098211015e004424681a30012100410482b9058207845a28c3717de30c421d8f750526101c70a41e1891a068c2a08401052a10e40c08e3303c2101c5f6412386b6301c15f82c2802308441048009167e300c10980af0802150421c844d0da2175c19980510d9219741688e171c220a541178be7064a273c0e9845900ea07840918bdf077e106c5638c01003638e4203801112bd048e0048259049e08441048b3f042602bc2008541089a1b2470b89cf0d9616cc369864b0442048c0a985571812051c139879d050a069c11f87ac8247122c24483e9134a269c20083a70246301432684730d7613bc211433380a20b04161cac71c723012110c1a10a82100474981570812300415b8c0a83031504200843b03021b24012ce170c5600920f0cc0b186e2fdc020c2510649009624683d6801300241088213015e08245ff848d034610041608c2b057230841498407184a11cc4a58bea801308445a18acb00120244612400984222d0c5f5804f08762b2c00d8213015e08245ff848d034610040128c2b0082385c4e781d300122f840ab82b71841055e14982c28013385c10889a904122ffc20982210012055c426841b03c23bcc613848309020f3c00a82bd07aa14ac19940418b9e398c6124025803612340128be10082173c7c040419c2e273c0e9841b18420a4c203895e804b00940e1804118490bbe22b81d6827b164c4c6413b87ee1c040dd40238622050c09e81410276006c65c8d9f143a287c6cc804f05ce36046ba80911c7239fc33485cf0ba20bbc32e85c3209a048c35585e7004600fa031c01b019217b42f585d30b86018c01f4447866e4042076c3f901d9055e14b815687570eac34143bf805e203a141c28314b50df629b87b286ef004c3b8435b87fe3aa2022c37d00890d5e1df855686930fec16d84a6863b09e42c684d10ad50c6628184fe861311946bf43058b020da45c7814118310a8e2bf857705ce10fa143c53f0e1909f64dd8c4c815f02bc1608ad5056e30d40138c43169e2fec00d8091044f22b47314163874e15140a3855702a61d040b187e883e311cc17589f5044e1b2a057c0af03e22b52057cc5918ae2d3c0578c1f17f609f461a82b5050d09f60e280270082310a057c22f015e387c5fd825104f90a1e01c811284fb39fc6214257890e0cba113c67d061107c61608c5718b207c42398c4283e30b0462b8c5907fa30bc5fd8b4f057e0ae46218c51186a054420386c90d96385c2d98f75084602bc27d8c1e839f024454541718cba16bc01382eb02e20a8a0d8c4ab0609055e0d18f8282ab3b34113413f88c6149205ec0bd1df5047e141827d01b7012c0f540c795c634dc698853f1a6902be109820909710046008802707ca10f402a8407079a09dc28f81f1023e095c057813f039e186c30c86150cca172436a86470b663dc406d84d30d661aec29d84ef0896108c2cb8273018e16f401f81890c0104fe09f89b5036104fe31c85c10b5e18247b88f3f13ce06c2057c01104ae047c0f8851f04ee009c1f283cd0d32055470b85af0d523dc406d84d306b602bc0b3813f02ae171c2e585ef0d8e032c1a2836f092e3ed43148a9282af04fc4b4803f038613642be818d0c4613dc35a853b068a09cc75a844a82ab1a640088257023e07c428f8277004e0f9421e8055080e0f342e085e90c861af40aa81cf0c3619947b880db09a60d6c0578167027e00fc065818d068a0dbc13986070846163c37141558b9e170432685e10022095c013815502ae036c01f8f71012e198418e866d024627220aac6bd0d36190c2f485c10d22047c0f8851f04ee009c1f28407079a02bc0b381550a3200fc06581c30dba063431482730962125c2ae84cb09a6108c1bb847b0a8a0d2212bc11f0a3e09dc01383e500aa101c1e6839d01520c6424785c10c861af47b886670c3a1aa44da81b102ce05542be828704e616342c784228363189c26c415584ee) (ReplayFast.packedGroup 6 0xad46b642a1811a053403b80110412100415082e7163633cc6cc8d7f061207440518a0112f611cc25985d10bb216cc369842307ce27e2150c011029a01dc10482a11b0233d407c8b1c8547028c03142a1811a1004008801f04120a8c17d82b5145a0c342398cef1ae235940d180a3091a0a82186ce79089227a436842fb811a1004008801f029a01dc58c8d7d1ae60b4671282c381222042151c08d002208241a2898b0da21bcc3318cef13ea33b2150c439080e08042ff415b887201447308f1903550236109808d17ba084c0468ddb0022084c0468da302820a8410484b901f3028c0488062811b0044109814d011a056c0a080f917b60b9c1098bb9178a082425c89f50d92385c02a8b6c82b705341098da107fa023400882a1003a01dc5d281431b3a0b9c6c2866b1af211cc408408d842602345d280110542082425c80a300ee19ac031408d85860044150801d0412084c25c808d05ce2f5c4f28cd8811b0b4404682c300220a8400e8209042612e40a682a302b602444f28cdd198a0ff4408415b97b62db40ad83fd1c5a0b9c3648bb91c2e0152168c08d00220a8400e8209042612e415183e30da21b4c2eb864b140209c41288b6c811b0044150801d0412084c25c814d054611cc0468bda85870044150801d0412084c25c80a3029a08441d385450aae0b0c0a987db05a211cc5ed89e514f90b4600e83e31f4e1b42161c21300220a8400e820909720a8e5e289e5199d0a86109807716762c8410484b900222b0c00f814113ca2bba046c9e519b9015e051801d0192023424680a3034611cc2a0801d07fe17a42f685eb0be218ac36685b30de628bc22284b704ee0954128825307ce0fbc21c843709d613bc50486e30076015c2d641d188e64084500405584a201540e8427d9ad20a4c013819d196d096612c814502822f5212ccba30286366a127c541091a12f426d86ee847f028c7bc4221834638ca100c5f30191078667b814116fd07666cc8df30a8237c20e5c1cb028a050c5d041cb9d1a36620a6c2b7057a07642418481039601dc109821103c2289c216822105d20bec1008eef029908862168213144e082413081e70906120403b821105ce415c110852b06920e8417d83d48443054c3d98923061105360a683c4840319fc29583d5069107860e58211029a07642168213144e10c410481cb04c2079c241848103d211ac00882110e6e08041ef878903c108061178a611e823ecc0748311094615dc0f483fb05460d2404a873b0ec21df450c877483c31ddc65a8d7d1ace025452082e71ae5076612381d904963ada0ecc077057a0844125840d00963bdc3ad41cb80ee084415e8e7482b72f542a08bd682173e942254077848e01da084c27d13760d1c19e8dde81f305140a08bd680ef08440848f0d0582092c08580110412084c024807705ce155c512871f0f66155c780809501f2364408b8d971fe2365207cc55701f2056c6cd8d9919e632dc0a88fa50cc5056e43484f1125e14fc6cf40f9974a1ae46ce40959ac60d141a18d9c80ef012410881091e1a0ae4160824b0096042c11f803900220824109871f00ee078c2428a7b1dde0efc7a087b301f2295c04a83450faa24bc48688cf125a215443d84f1039502566bc8cbb18fe35bc53a8d8480ef0ba415c810b012a02fc02482090e3e08440848f0d0582092c025823f00720044109822f03d63e5c2ac81d313f601bc0ec807706ae38c41da856f142a121c0ad81e1112e389c1a281f99b5e36fc66e82011bb107860f08de3068a39f412c84f1197235d453a8c7a83c332cc6c28d651ae22a9c6c0415b844203e203bc2e9074e012c0f083c50a6e16a403b8f410b16056c07c81f91b9e2ef461d8cc71b9a372c1ff801f0e1907e64bc88af121e09a43aa415b94ae1e240fc8979115e3d340ad834506de05045d788fe83f31ac43df890d013217743068861039907861c583b90f6603e4781815b915e3d340fc834504b235e453a8cba81f331dc6be8d73196a29d46b3409585d2012410881091e1a0b04025823f01f2156404a40f9890a40bc77780f58b3e0f1204ac0f90572042c1b2804904121c7c174821102123c34160824b009608fc01c8011042608bc0f58f9701ea0254099815b1d9627ea07ac2b905820d5c0f080f5044238945d982a111ed08867138d171bda334c0c08dea81eb03d462483450672389c6c740f5912e39f4127825904423a8407a42599ad613c46b7424f9b1e13c46c542218fc60d44343869d06e507864a681e1112e3bfc6778d6506ea35ea0f0cc491c4e377204ac3c501a626740d281e103f2253452b8789038e184430785e10caa02543f2890d0282285c6ee88d083f325e4411890f121a071c8158a1683c307844a68e2503f205044bc41e194ae1e240e3860b0c1e18d432a89771f19058e246894a8023092c108801100122b4c5a6801b185a08246068213015e2fe4128812318a60b9c6208c3901223b82091c543028e283c4c18270808f1e443db87b48023084400482b91866004462a8213015e0824606848d07fe2fe42038c2d04a226f461c81090216011c62784f100921c7c092869f0fdd011e6168c0d17f20944123810b189e13c444e80490e3d0046108800900220adc6194011842600445138009042230b415e80af05822b4c620846b189e048c6299057008d))))) (q (q (q (ReplayFast.packedGroup 6 0x194406280d90c1a193437381111dc60e4c4ae822f122a20a40e38409039902a613a827b108d0186183851b031238c42b7858b070e01ec0308859109e211c171826f13ba3c24428864f08de264a030c51b023a0624038845700c2225c1378a85117a21b417188b911950186038811d031202a447c873511a60b8c75e82f91e121afc1f8891f0cae018405080dd0c9a01fc77140a988ae01c428d811d03120e140cc80a90bee193c0a489dd018a22f41718a1b1196033e45c886c8153115c038851b1ca21a842e686b71cce1b747718393099e13447bd8029015219b407040cb9dbe012c3b7877d07ba1dd428d80cb05c61dca065c04b0ef21d3c22b827b1dbe1df41c3877b0b1a187c39d807b099e1adc327825f011b27743b0407f852a014414e40778b0e15d403b807f057a3da203fc077000605ba03bc2c11502047a035c30312f1019e2a6854f02ed018e2098b50809b01fc17f404184f2134451d402388760094364901e8023074c80d400f81a625f2001c21300060e9c2ab808d00220d1c10880230a86003a011c011004601dc58f820919ee028c0468003068e0e9c12c8ba31b0602444bd40238426000c1d38557011a00441a3814d0412084429f802302a61f6c0a181cb16e2123437e86ef0d9a38fc5cd4023811a14fc10983a70aae00441a38211001f05140a987da800702340a6807700220844001800f159e072c00e804117420b9c6c08d75138e008c2ea8fcd1b150106008814d03960234104814116fa01045ec400f8006023403b8011041208441ff800f009a05042a0806305ce019c5bb8aaf16ea11cc21c84450d921b3c2d786d51f1e2dcc15a8b79068a2512033c011028202341ff8067056a06045b18b65068a11cc127406780220234246854102820ffc0c08b5f0526101c110843916c1018e2a0814107fe2efc5bd8473091a093c1a28117056a2ea414984071d262d9a026c003001e02341ff8077002208240268b7115662e7c5cd80a305ce11cc5cc82fb1c5d0136046814d00ee00441048211009a018c58d806585ce2c4a031c06308e6007c04881cf00ca0b9c73c8cb113f23c647314065803e33cc5ab80a300ca0ad413e4065858a045c701821906a9018e6bf82e71ae1013600f83ff00c60ad4026806500ae08fc677406595e62c543318fa513e9018e21c829507fe018c5798b151622068c2468e3680c7014421c8295003e0ffc02b8cef1aca068c051848d09c5015e23982c2809b35f41688b18801f023403b80110412084412c81e1001e2e8c58f82e7003e3c946bb809100a2019c2e785d502e21b546b68663056a3652007c08d041200440f0848d0146068c12c83ff00ee05041738bc315822edc1848bad056a3de45e74003854202340a682090006003c5be8bd917a60106200854105ce2ed40208b68801f053403b80110412003c59b8dd701f23482007c011003e05344ff808d041208bc2a0815b001e015c03185cf0baa176431586d50da601341b183e280c702342a084010022007c386814d00ee2804575404d8802150424684b700d609dc340834504aa288c02684d104e628ec32384751f95015e68e82e71a090136246868100d609541a28277144612dc26885951475003e6da82e71ba1000e150808d00ee0044104822f07fe015c00f80650a82056c00181d1019e068c051848d0d0201ac1298255068a09dc065800f009a0b3403182f30402059427582a3096e38744ad42018022028c00f82010ccd0bce1ff847109de227c1f142a38a82123405183ff09a212dc7d386f280c7023c0314165803e0a8c0b286e5019219642f68645051e09ca166c405086e38ca151c2f30dc23eec4ea82b513b1032e008801f035617542f780ca819f34341738d0281973eac008400382b625940658541000601ae7a78a2e80070ffc2a0848d003e000c25b80a304aa033c4ad8fa70c61000e37986f50dde175c32586cd00d6000c13983e3009a165c23986b0819f150400f80c90bda174c32286cd000609cc1f1846d110d032e57c82e715e90196008801f011a053403b820900ca2bec59a80a305ce2c9402880cb0b9e17542d7862b0cba1b542f78a2f1446033c1518663056a2cc2151cb2b058a2c8c1b6840705d60a7c1c782cc8197004400f806a80cb004400f808d07fe08240328d111ba6068c051848d05ce36dc14a82010dea198c6e682b51b4e101c2ff843d19990196008801f011a082404882a31a3e0b9c683805100ca173c2ea81710bde33fc15a80cb1a310a8e04882a30021015e04683ff00ee0044104805716fe2b045ea8bc3034612341738bb706122eb415a8bcf068a13c44d14309804e101c1758955087a2daa02bc98500ee082418482e716f62efc02b8abc86130234150854107fe01dc008820906122ae455b8aaf08e60a5421c81a3091a111436486cf0c061b542038663156a0ad455d4309811a0a842a0898507fe08241848b77176201045b14309811a0a842a083ff00220824239805716ea10e422286c90da216bc2f88f8f16e60ad45bc80cb868a032a02bc0110542023402b8541061d0a86046814d00ee004410482a116e22acc5d18ba1173e028c1738b9b173227d417dc6c90da216bc2f88f8f0e0a2e5c15a8b9c8543023403b801104120a846cd8cf7163e0b9c0518d831aee02444bd800300a20d142e781711b2a) (ReplayFast.packedGroup 6 0x24b41a28da11ade368c0f88d78844738f417f849d093e088a17dc307127d0be62b48f8505ce1ee409f858285eb35fc02589791d2a22ba179c51505db0b0408942d19a5613ec6c042cd809204c2161c90d0f7d0ace6a382b31aa635545c68ca71a5e0ff4239804f1c5a1b243688e170bae3dd40d5862c85670aa41608b06855300e415441cd839a1b5a087c01b07fa043a154cd47160e2e346538d2f1aaa10ec7318e7f04a2176467286d3041a39846ab42a39ffe19d44b742a1963636640e28d30853b007c00e8ab28503113c783828081f703ec6e283371ba90a3e29f8d7e85031d343b582310ead05860b08e2c84b3096460a427d9f163eea12ccb4104b22b2460e827d183611cc1fe82b917d230446098151080e1b243658e170b663dd42118bfd041a02bc27882bf182d09f612c82c11591096660e809100362fa412c8c11087638142ec82510da62ff4730820d015d09d67768a6884e710c418b42599682398c5f4421f834e1b742b3821e82ab38a4159841702a909566e985411ba902a62a6854f0151094e12788fd042d093e0b4871c847f24244fa4227832e039c39742218d52384c7bd421d80e61a52109c199050108263ff8fdc8107020c18e404181060102100c083063107860418f4283ab020c30041678106059a0e8c0830ad5073e04186e282b3020c35d414381061ada081c15902063e72041c1d1130a26cc0ea808313e6050c1e683c90796073c3e687e10fbe075e16a8a45073d073e4f981cf079a0f2c7858edf0f72278419e87c705c61f42041c9b3079a078404181d70f99020e17381cf01060a9c17e830b1215020e17380830552073c1e483cb126e3b1c24e89750f0507860e783c907960ed40f082e3123240c44f08339070a27520f0c3cd07921f2c0ebc141133507560a983cd07920f2c17383bb0782241c49b8a9b0645074610a81cf930a277c1e589eb0802073c4f981d5136607441a089d5057a0ad415f89ff13b22594441821113e107464ef89eb039e27cc0e883b083ab14fc1a38f2703a31ab436786f71355073e4ef89eb08020f344cd85411c220b9c4f141cd8ce61a8417a8563072505c60288170836700047608bb2812b0254000419d9cd607aa0cdc0d7178d062e2b78e2082ef05dc777885482ef036c12f88548213016453f40b98172042462380ae8173042462680af0676311203bc0770171016603b805882b301dc0ac416f80ee1e8a0b2c0770839056e03b8a96829b01dc3bf414b80ee0f4a058c0770161049603b8a38823f01dc52740f980ee15ca029c07700a5038603b838081bf01dc25d40dd80ee0f5206cc0770c79033e03b83d0819b01dc1e740cb80ee0cb2054c077033502860ed90248117169c4b3407f81ae1fb203dc419036501d615f851480c3063c09240098006085a000c00118560b0415b8acb168630946108beb0122006c01382268003309461680091822018456581c500020ad4610802713ee1b142e48973168500066168473001230440308acb038a0ff46148a9f0d8a172400080911685018661683fd0012304415c82bf184a3084614847317d6101c27d8a0d1c5900a6777806103be00a2030c06100520e1c76f861f00ea1f643eb87bd0fb61634183818d0f8e289471883dd06020e9c2b687d3058e01ec14782370f2901ee3ed86570c9a3b8c1ca811904ce1ec203ac06100523b7c03a8933060e23ec51282e7060101d603a807b13ba234203dc07500c20c1c4ee88bd00c201d44ee8e310ade0e1403d83ad0a36047401481991dbe187c18082c71dca1aac35085fd0e0e40dc465807f112e2a14042407f8b1e062404581490a9603142378a1b019d01ee03a806100fe0c1c05083dd13ba233203ac061031200a41c3819900f6194c32b864f0d2e18dc2fd807500fe0c1c0508f4b07ba0c042348299119a249c16c8a25070a40dc155827504de0e9c48c808b099e2a3450d88790466037c10e85cd06ba125419080ad02360c9a050c08d11e501fe046892480eb194437386570c9a17ec3278387009601ec08e851b075a3b8c7ff82c7060239f42c680750e62234447b827504de25741768f450d6e133448a407586220eb40c483070e5a22f41c28e3104de1a2c2b782f91e12022c00f80a51cee0fc403f80dd11e1018676f861f00961cec3be808d0eea097c3b08e9b00c2012c3be80750e7502361da8a2480eb012c0464061875a146c08e818b0cae17ec326868b02963b8c1c980a5019900a676f861f0096018439d877d0ef21c943a780cb08ae01d412f8a250ec23a6c1d383b513ba1dd432b864f07e20be42fd8e510d1607540eb801f014200a40ce4061870e3b7c30f807b04be289471883a7076a162c05480610fb21f5c3de879f0fb61f4c183818d08ae146c3e382e30fa2133c3ca86b7046e1d12030c0a91c6215bc2c5838700f6062403088d51266216c49a8929060e036475e828f112e08cc542888081b323ec1718921099e047422b80710312195c327864d02ce394435b8e670a421ba41c8882d06a610844594061831202a4718856d0ade162c1c3807b00c224944668853124e0c1c4ee807108ae23cc329864f05c618dc48c84cf1eca229454288790466037c10e85cd03da3d42030c189015238c42c583850332047428d80610e62215c468807104de0be44ee8f090d7e0fc404886530cae)) (q (ReplayFast.packedGroup 6 0x28c12881f317a6072c2a282710c86191c70b862b0d9e0f5c1f2844c83e72da45be825117220b9c5da80bd17821434374861905d618bc5d581f31c06086c5ac410b972213d41358b4b068a2da45ec8ba1087615040858e6084d72e845b48bd9042a082c5ed818116f9084e28e893a83b30dec52940cb9cae084c0658f4d1c3212cc0ec8d9d1bd237d427d82471895084e4578dc91baa35fc6e98efd0a8224d20f8ce6f1c76084a0cdc9dd15123b9207dc4c51d6d03d61588569056e29ea06ec00304fd032e07d8edc8167005c4c0406d8166000c23581e7205e121406582bf01ba2e946d08b211a6e19ac6b78da307fa071403640dd80060e1459c8e710f65032e059800308d60b1403e80cb17a20acc6d58ded1bde3354203823f02a2013c2128dbb0da207042eb8c91035600bc02c80ae819702cc162807d090a40bc0f1800303ce168406582e720ae01fc0248a070f65032e23585610196090406e84fb1b5e36fc66e82eb14aa3dea06ecd3b1abe07c469f40cb81961eac06e8d3b1abe07c46a140dd8116037407a8daf07fa07044fc8c850d963bd42d984030845037646380dd04de245a07ac2eb142636fa06ec07f0f9d032e6d88cdf1b820bac48b88c704d61ba2059c2c10166000c0f382bd085a397c24084831c4203d45d240b3858210b40598b3b09062c84577819b09020fec065848701ba12e44e08b2e83370af42418e2100060b04059845b03ce0af45908483085a397c07ac19b03661eca059c42d1cbe0af4218800303ce0b040f4809105520a0438089b707be066c08980f5041602cc3c487371b2d0aa6048842d1cbe07a415e8003086211ac1548d3b1ac229cc6a182e71ab6415c1d4878905ba0b6c2c442cd848e09fe06b818f1e1a28aa139cd41011509067ab80690565043e6388b0f1ac2357c0878d4e8447117c52c421d8b263912078c0f11cb9055e0cf815681db137c0764137878604da102c1a1129507ee1428a1683a307ec455405380a6131a0a7c3850225022e41e825f107a022c0a78edf1079053e30f814e8117022c3cd861f1079022e09c808a83670c6c1668e6e811720f43cd882b01163b7c1ef8839108a0dec41989ed0d5619644ee81e7103d053e41e8841108a207c3cd826f00961d344ee86570ca217ec32686e7144a053c1d3882b10723ffc345833f12b9053e1da83dd04fe209207ac42d07f502ee245833706a20c7a02cc059151902d61c48902813716440a78548812b106c20a830281270bf402680b5095501f604d809500060ae415f82c100fa35ac5d0820b19ea085446b8da1012600bc0be813b1d2e06cc6c540939b3e36046b58c7b012635d41738d9918f635ac699821b01ea362c10a80bb11ae14544db83db111903d619a85b6817736646cf82151fae235c28a8da10aae0b7416d853f1bf6224a03ec09b012a000c15c82bf00960b0403e8d351ada13ec07a80bb18fa07041f086bd0b5e182472089bf0bc60d3c6c6821b1d5a33da05dcd6d005e05f410a80fd041604ec6d180bb19ee36340d9c33706e903d669a84fb1b0611ac10a820b0a2a368c67b83bd18fa00bc0be813b151a3a5c4dc8d8d066e39f203ec2b90006025403e83fd01ea11cc6b28d2b173632cc10a82930416361467783bd091a31d438981d302c709047b3407d8806101c2048c73005e3bd474e83c701fa2a34105807d12a103d61fe809500060afc160821511ae108c36086cd1c5e38b41f18cbb196214fc1738cb68137025406282b9057e0b046b38d931c4a3654149840707fa0f641058cb519e206840b1409585720afc16080951afa359c6c98d95173a026c173823f1ae5026e0008b9d003e364c6ca83fd1c4a045c0b08cb4812b000c15c82bf00960b0404d80950a2a09cc38d820d154612640a9885d1d92092423080f51a560c1403540f5800203d41a18d7f1b363664411890f08e608c444540f582a622bc6bf891109aa1ef411887a6812b026c00182bf058203d482b81e7090a06cc556836b041a235c04a892c8367054c0008d31060a0d0c3ea40f58582000c04d81b305720afc02480f50ad23d040be832b0ade15fc78e814b042d03d642e824f1dce054c000804b14ae03d40f58f4b1e9a243c4bc823706d106ce0a9800105a235fc48883430fb103d677380491d22065c14880b10ada3b6c79e892301be0bd204dc2e70136000c7fc8eae8137000c04d821705ce0afc16081b304e640bc24287b9009201fc07a41b380060b9c04d80bd0572085c1118a2d0002012c16080390366208c6c18d81142235941688d2b173635c46778e5319660ff473c8407003e3cb421384250926124435e86c50d8e11c423681d11c2e175c2df85df139e3f0c32d823a8367000c04d821705ce0b040d98d811a5635c465981c118ea00bc0dd81b500ce01840e98e9f078906ce15c82e70006026c10b8223095a0e9c15f804b058206cc024824f10ba01fc7fc871f00ba25e40888019032e2a640f5890f1c0e119c11883fb0eb61d4444580670652165c48986510a3a3b5a0d9cd351a66349c0f88d2881370b9c000800305720afc02582c1040a083446b851501360c2472b819314a60ed47ea81b30cbe1dec47c88d30fb224d4493821d123d026e15f82c10006083446b80010572360c6c08b9b1b0a0ff400f809b1af63f542548ead01820e5c4db82528613) (q (ReplayFast.packedGroup 6 0xb6417380b9115e24443ea400f8142000c023821700d60cac15f824f00fe012403e804b05720b040f5800f07be40bc53d845d04ce040c1738ade8143000c023821700d60cac15f824f00fe217403e82b90582077c10181dd020615fc2b880d305ce38840b283c480d7000c15f807f0092012c42e8047042e01f41608515057202840be83031d5a01ac0ef81e30186382400c8135025a045c6a08e98822f208c48788af1e9a08dc12041038aae07ca061c0470006085c02582bf10ba0124127813b00fa01fc15c817d1d5a01ac03d82c103c6077c05083030a2a005c1bb805d040e0b9c7428ee70172248c0c288af1a9101ee0d781fd133101ae024804b10ba3bd40da807b01ce089c0e883771d5e066c44b83c50171011e0958003057e01fc03e804b042a2174106804905720b0438f8253008e040c035878f0566030c0d4406b80fe012c72b81e7032e13840354103808e04ac001804b057e085442e8049057209c472b81e71d22065c081811101623fe416c82e7115e3d34065811684e3030c0238003057e085410680490e3e04ac03f807d0096217415c82c1022e06a677387b3090a130c78e8dfd1e8206a445740478092083438f812b00060afc03f807d042a0ae416082711a9634e46718d4d194a09641fe8407087609443c08d450f7212144eb8047018605146a44271842a09c413f891101870124106871f0256000c15f807f00fa0854127804b10ba0ae416082e71ff2017475780190f66030c2428a0b03d60be4818427f842a000c15f8197022224441738ff884e3000c15f8215041a094c095807f049e0ae43c78e571d221f540ce87b9020601e46e482e71299094e525895106d60b9c78e412b80060afc03f807d042a093c1608e7b070e0bdc124812b0f650906159825906720d146a8421f80162cb2109c4810819081600182bd042a0bb20fccb89028234aa0f7c8770462231a0d4c0cb1e9906761d384c70f72126c1d08a251245064603c87d482071ee4081412788aa049a0afc07302bb11547248eea82a7067446741278b2611f208cc2b7161a0af4159811916122bfc2a2821504b2054c1a181450faa3b7c3ed411996022c3458282e716062ac402882eb1f7a19c42ec8aff156206ac10a825881f7104c72f80fa81b31374744409b8a6239ea014c213005224741208931013a08d4129893304fe07e43eb88d113ba194c31b864f1eba06a479f86510dce18fc138826f0b1a1ccc04d8f2b11521474093852f03de1c5c102409b813a084c1208931046a00a448e8253126609fc0fc87d711a2277432986371eba06a432b864d009609c4137877903121cc44928ee51ffe064448a809a805324ac1208931013a084c12989330b1a07e43eb804b0ef206641bd825f11a209c413789dd0ca6193c31b8e510052036435f80c50006161206cc23502be057408c8957043e036401c867902ed084e109827f84be24aa109c253126609c40fc87d711a202741208931046e21f42c6804b0ef2062410983611151084e4ee86510dce193c31f86570bf609bc28e84e70426049c42f85650e2e288c2148e2c84e30e9c512892a84a73b7c4954241870e24aa0fcc61f125507662ad856308f9066e0f58ef3202a25f20c8c19b1ffe0e34784406181ae0182065c36f019504e62788506812b0e1c4574031836a00c404a4135833202c204ec09d0f32187c41d409d9076027440681911062076404584cf10520dbc09c825f201e04d4117880301ce07e441b8715018a3aba0fcc1d904be022c40e809d101a012c3a58829135e210c1d789cd0b3a1c4209ac1d90116097c40e859502720274807880d032220c4267882906de012c3a5818905161abc32b88430c9a26bc4b88836813b20ec04e8843032220c40ec808b099e20a41b7825f103a1abc13788030aaa2a1441b8577026a3d1a04ec83b13ae20740c8883103b2022c267882906de012c3a5818906c2200c7cf84ad013907661c3883a832320ec1c3808b00961d2c0c4883b04be20740ec884310520ebc2598191011a20da0c8c26f0b22146c4e88191018a08bc2c241d983b220ea0f2c0d70fb906764968237104d062e1bd818b147d032e025878905f623fa03ccf110fcd01d628e870b044a13240f68641039d002e0ef800b077e3bd47b383f51396082c15f822680170afc0018197052201242b8856d03ca077c0ce8e91059a01d403c8a0701960164105843f097207e420f83fd057201f44488ecf07f6121c005847312f2386413688a30eb9002e20f8d4f1a82002c64741f985720b040fc40cb8492065c03c82910ade1c2c2b682531c0221740248019049e017450382170f5e15c40f281df033a3a4416682b91d9e0b9c1bb8923019501d603a82bf05720b040018def1b6237dc6b082410a2a09c466f8da30416070425c8c9904a200bc09d817d0e3e3a5c45883511bc902be0e0808a80eb02bc0258003057e0ae416080751ac2217413882411bee376c0e0806d193202846d187ed17ba0c0c0a0873f0f9e0c1c3f54271848209ae28a808a81db03b475841f38172225a0e5c37f1d59042e0018b6917b22e8421d81cb17b6060420085411cc22df436486cf0b5e1b54085826b179a2d2c7158bc9056a0afc25480c1065e3f545d58abf069e0e2c7b7868908062a3c5da41cb97b22da421d8ba1000608541068b4b16fa) (ReplayFast.packedGroup 6 0x10c03782bd040a35f46c284f5011501be10a896b0115017615b82bd0aae16a451383b91c02294c6408a568087010c02e82050a2d0176001871a80870e1c41f4039806600e410a80a1051e361201ccd83042a0282019c031014e0854019841f000601ba019c0330072085402182b71aca15046d4404380ba360201ccdd7056e369a019c0331b9a375c16082e7165636dc01c82051bb500e65e1801b1b06000c6a6851909ea171c2e2863b0ba608ec137899e80670a6401c8043006601f4160805d8a823762021c00b040a0b1201cc29900720b14173805d008635c42a082051b7101765cd8541040a2f12021c0270a6e0844028801b05ce00e406b8e3b1cde010c2e0865d209a0e2c1e2805d08fd029e10a8031014e02ac2a082b5057e0af41b683a7018a00cc5388dd91b520ff41738bc51b72006c0018d4f015a13b47da8873199d02b621c805104fa0bc400d853d0a7215040a181cf0d1a1a8c1a680b10e4e10e4203829307fa02b430140b180363dfa056c027052619742d6839d02424132055c0a7056a0af46c08d650526101c10a82e71ae210e4055820b19dd02ae6c28d8107fa068c2468f2d042225aa053c2bd1bae029c1ff82151bb5029e15a8da7057e2cac15e8bc30036375c0838e8f1a9a085452340a1930e0952047c02f006a0b12044c1751d96047a037c51504e500c601880678006008e011800b042a082c03780450112019c64981811bb20714596408981623532022c0a11a5500967448e5501de0cba011c2c1057a081410580230492079c75b80bf019e03ac0df8b2b15d2009410f402384160b0415e8205017e008c5958ae9162a2cb4012caf701862c9a011c023040a082c15b80bf037e00946c18c75196636145cd8d650526009c022861b0da2273c37b81d31afe3a2417380bc808b2e6c00d8cb3009e28441058cef1b06394c06285c90bae16e401f80a70156021c044808f03aa07ac2fc81d3139e385c7bb86c90dee0522012c205057a082c01182b7017e06fc72980eb08263adc0228025199e2f146d48ddb09723dd4027801b0526009c30d85d70b7202b46e38fd7071602bc5078db905ce3752012c2bd040a008c10582b7017e06fc0758eb7082601142968e53083e03ec5358ccd178634446d38251009e006c14980270206009474085c10c36186401f85b90c5e022404780a7015607d40b382310dbe11e444d410384163444128843d1b6e0b9c0918dd281f70af410284e90416107c2a084010206123407d84b707ce10d421c843b0dd61bcc377817919822d8c65e85af0b921b342c582e70036009c7dc8cc9007e01cc0ae8962820710042a084e91ca633ec6858c9d16ee0a4c013804f0036185c37785b5088e12dc04f82571a1103ee2008541091a12dc37786cd1cc103ae6468c8f18ba319464480c3887615042008025091a13d47cd402384160b04102846b018603ac6a68ca51a56353c0118ce281d7033c07581bf16562ba4596802315ed03ae6468c8f18ba008c63240cf962a06fc63a40c389060b0415e81e30416081407d8ef31d12004c05e855f017e030c6c28d7d09ea035c23f886905ce35fa061c205057a0b0410581e31de6004c209852d01f6035c23f87b2817f35346528d2b0163353c0c08ce280672cac54a8b14806300c4001800b0066081405f80b11e5d02fe5668c3f038a0962058c00b000600cc102806f087602c40e9801f017e34f2058c003001602c408540bf828202840fc40b19712071455c406f81623292019c03300db000c029c00b101100ce0198003001601b46eb40338006002c20f806d1a9a071459540318016000c037820500d200cc0db81b500261054018820d08360b141c480528163332c0e28ae8815f2724709850c81432c540e28d8080cf2bdc0e28d0e80a710641fb83f5098e14dc515806712220ba417285270f4a34ac6528d4d17121e146714033841a106c10282c5017a06e4173809902e605ac0bd803301d622dc130815b202a0ddc02989d70335014e29a8052813308a453481bd1e3a3e72037c06f1a9a2cac0e288091bad01be404806d80de02641fe81c51a5609646528d4f171207e400e806c813330fc6c08ccb1bb2042c00e8141080201b2037cb29159a2c545748b2d15720ff400f814100db1504386406998da403456e81c11651011e14486530df6229a007d02f03d5002e0238003058200e415f82b90096145403e800f0416012403f80fd00b20354546871f05d2013405e806900da395c0f381df00163a44302829106ee15bc0378f410f12295c0c8818901323c8c6a040999e9a02642ed8e5110c501b6024805905d20e9c06a804d00fe031428a804b007201b40f58ecb019e02fc7d980a114a6034c3c48a5703221d6c0c481a5155a14540e386110c1e178432a81fb121e350438c88c68143145428587c3100e225c39b8d4106de164c1838f9511421f2411b817e80db0f7c24287b280d3011c007820b0006012402c80bd01aa0ae402682e90e3e0afc03f807d0582145402582b300d2028424287c305c201b46a040a183d63b2c06780bf129a01ac5298e2705c237b2035c90f1bc2208a034c2b30a2a012c72b81e703be002c748816300d2150470c8d411b9602bc644406980d23d346e6400f8006012c15f885d008e085c024807f00d60cac0078e5703ce065c08880b11ff2)))) (q (q (ReplayFast.packedGroup 6 0x1c8a061c04b0e4103060258742817f012c3a340bb80961d62055c04b0ec1029602587888147012c3c3409f80961da2043c04b0e91019e025875280cb012c39c406380961cf2030c04b0ec5014e0258766809f012c3b5404780961e2a015c04b0ed900860258764801b00440e28007963e000c57f8007040a008458a8ab3001a2c842008ae71c5a1b3c36a86c90cba013c21d8af3057a014c58c8b1309ea0b9c7b583411635001e008800d00422bcc58a8b1f07fa000c57f8ab315ce054436486cb1c2e16bc2d98f73139e096c0e9802b00ca2a440e0841b162208fc2118b1309e613e42768b210afa0854173800715560582015cb1500222c7c57381510d9616cc0018aff001a02744fb83171622022c27d82b51631003658a8067008e11ac0108b15010e084458f820516422acc573843b009e003456d8eb70056074c4e7861b1c2e16ec36486f700c22c6a015c0d900c500360438b1f162a2b9c21d8ab300422bcc1028b21091a10041088aff0346086c15b8b110526102c01581570bfe25542e78633060e00344ad4087962a019e0088473163d00861058047163e0834590800315fe00442798b1508e60ff4000806708461af436185af0daa241458b84a90182044c15a8b11065e0cc41a7829f054a0bac0108e0d1625019e0088b1508e60196008840915b6101c58883e707fa106c0e984491566184c5734047808e2c7c0008b15040a2b9c559829d00ca11ac15b8b1105ce2c4c17586690442021c0e98a7503d62b6c1248eb680cb013c21d8b21080238b4364865d00c30194029c2cf05d60adc5884047963e2c6c000820516422b9c5598aab053a10041434045840a29ea01fc595008e0a2432986fb1eaa2212013c10f172900466c0804b000634cc03e8b1d1b3e00442358a7b03ce0c5c65c8ba10876398c04885d905021b4c5258449041a10046d0401180fa2e8400180110002044c03e8b1d1b02024400d82b51ad6009c01f85c10b8a05c42e98d750e060b9c6cc401180060044735807d163a36045d08091009601146c982151b4212b428a8e4d0f11011615a8d6b042a36840228cb900fa2c745d080910036367c7318f1b0b9e14fc0b88d9905ce35d2008cba11b02367c03e8b1d009607ac0088cb8808b10046cf402f91ae09aa007c1ef046a08dc43540058016000c0298317005e078c002800f090a2c546c080451966006c1fe808b0342013c21d896b041a08543dc8cef000235ec0518297092a3cd463a841b1aca009c2d8400f83ce00c40298485000640bc0f48b39100e003c7368266805f000c02981e91a9a079c6c1802f19260c5c242808b148e083459c800e805f000c02981e303ce35346eb8a7b03d20c5c2428067013e291c04581c1191a00bc030409f80a6078c001902f03d229ec6a681e7062e12140338129199a360c6eb820d042a34441b8825104523d9c3fd81c11919019e6c18dd7013e32340e0808b00ce003a04fcf6706c2292c3e18067841a291a029c00303c610b4218820503ce014c1058e5f013e089403380bf0072201204fc053085a082c29682051cbe035c77781e708623a2471480bd057a008c173808b09aa201c49e8d90800b01bc001800b0226085401c8031178601bc5de8bc5080208445c484f50016027c25b86f50dda16fc2d98239043200145e082c50272380c5aa400597362f141088b89006201bc5de84f500162ae401c8bc30802027c25b86f50b7e08ec14286f30b921bac342805d0cde146400280bb1776035c753409f891a082c5bb406f813e0844052809f00ba0af401c803100dd029604f820f056a0af45e08ba700722f0c1bf8b77080e0a4c1fe8f1f177612547498b62813f2d1c05282b5174e0afc55c82bd178202ac5e183fd00062e2428785c10b8e171470b85af0bde1b347b8834f013e2e6c064891105ce2ec47cc8b62814b02ac018800b15720af415a8ba700062f145e083ff14663a3a04fc09f014a3e245dd40ab803a002c55c409b8a3a060a021c043160102564578f4d081e032a021c2eb160500b610a802d01fa040407f818f032e05b40b4803300961454531842f056e263c181820b04ca010c4d68094808700e40188042812b3c2c02589791c3202541be83af173e366c58d901b196d00b6001838901560e2404d80c3071200b421782c11c76392c80582dd05be037c1268a31146e065428940c380660ba204dc2150a2900b610583890496030c24f824500960444089885d005a01dc124809b050607aa061c24b05e502c600b857a8067000c05882b707120b0471d811305ce0bfc0628e6f009610c44c4838703ca107c1d3820b042a03542628ec914c617941e2824904ca0e940a6858b0eb606940b78187006626844bc890f1c3209bc14686530cae18342fd81c91d8608c43a84033806200cc02140b18712145410a80ad871202ae0058112814f13440ac40a183f20962040c4f3011501be06b806f0096082c0078e6b107d003e403871f0a5a3b64040800e80bb00c401c805d00de000c2d48511011635041b685571e2e0e9c1738edf0772082c7488efb06fe3f5c0508ed9187a202c0c2878f04d22a1c3fe40a1806200e403780031e2e3b7c7488529191501762ab83b905ce289c28b82b7057a3adc2198e0100ba100c7518dcf1b4a36cc6e68c891b860a4c21c8401033e26c2037c0031a56) (q (ReplayFast.packedGroup 6 0x19a02cc421060e049c36f867712de0a640c5402b9dbe022c015861f144a38c41c283870f8a0e9c1da856f11de238c08e805911ba0b8c73b8f8511920484188829900e60734554405981163b7c02c81210061016676f808b11aa0e1c477836f099e108451283b511c638c42b8856f0b16187c3e28385055602fc37c812d0a0a21d4117870b03e23a9402c875e817f0c4c1b786930d420d643848299058e0bf205ac4b31179022e40d861f0f26206c76f8821017e02740a08819102a04a406888130116205c1bc818b1c6203a414c856f016a0d9a045c09d0282206440d88150252034440984551dbe20840458593099e0dbc77c838514b9034640d810f1dbe208428d813b0116046417183010532205c163831306de0342094c08b10363b7c41088150966050440c809d0b2602fc183881305c6205c26789ed06de04a20a0c08d103504ee1d38a25103502d618882a28117022c1c3881a813f0a9c08c4095816a052a049c10303fd02461c48952804b02440128095013e024c0c6823311123bc407d413980162b82040c0811b0904d653c8f9d139606ea040c011001a0202097c3111c4504b6268823508422992095c12b07723ce2095c2d513b628d41dc8fc7025e075c7c441298b461a942a386fb08e613f2091c3b50a6504667a5810e81bf046406f410382060312090c01b1d0e00aa08cc0eb075e03d2024d027005100060008048808b0004022402d800200b208bc0012009012e000804a80d700040354029800200a204ec0010139045600089908217000408541038002040a07fc00101fd03ee00081fa81eb000407d40eb800203aa077c0011c01037e00080de81b3000406c40db80020b4a066c0010a15032e0008e42818b000406540b980023ada05bc001086502d600085aa814b000442540a38002231204fc001127d025600089468127000444540918002028a03ec001013d01e600087c080a30004438404d800223aa023c00111c900de000889a8067000447040258002253a00fc00111b5006e00088ec8033000406d40078712044a002c04d016e024a000c00100321212000c1e71dde037400083c51e560014012801900fa003400d4005800203741e28f2b000a201c00f807d000e0244043401b80320044001801b1a69007e00f8001074e0374541402581ba1eca00fc0330003000400f84c10a11007e0f1800112c2131c3dc80dd000a39cc001800b042a03bc00f8923004a03f43d98464804b015412c8305171e35646548ce71a6200744f2401f803240bc75583a08003000410580190006007c8178a7b1df63b64012901900aa00dc5c98b9517062d740c08b6e806f00140638091008d009606e84d5100e2ab4698401f803229ec05a4001803229ec05a801914f6007c117815300020afc15c80b91e823ab410b4001803e08bc00c902f01ba3aac089821704ce072c3d983a11246000200fc0dd00060c1406387e88033000c0f381e3003204540dc8ad1003e009477780dd006e248c17381e7057a10b424181b30f66364400f80251dde037449182c7056e0af40f38019022a26dc218815300c60b0408980c500f237e408e81490bee1a843848ee5128500de00f82e7085a166c1028550803f0adc15e81e7003204544db80e7058239bc0898eef085a0374174801f078a391c29184a6803f19fc3ff83f904e9006615e82c11cde044c15b842d00a2007c01b852b00320254104401f80a20014160801f057a0acc15b8eef0862033407a80a5012208145c28b95170e2e2c175833711e9014600282c1003e0af41598113056e3bbc21882e7004a00dc07a80a501222e145c58051171d00de7eb8ea309be3e12012c2e7057a078c1608e6f1c76044c15b842d0b320b7416d80b71dda009401b41159dde10c4556410d81ba1efa044c1551c05015e0448ed107ea272a000c007002234c46ce800114ee362202ac00b008501461a8891a80872c1400fc00700862c24586801f04b22ac40288b0b08e6258c3648e1700aa2c3c1078af11eea2b9202acb0d04162bc40c08ae480a3010c5848ab1028e2c342a282bd021a0acc587834107661ab436786f715c9007e0288b0b021a001c5878b0d0802010c58481450a8a2ac400f870d15c9014600380431612051458683fd08e62ac400f816115c9010e0038043021a2c2c55880511619010e58782e7000e2c0c5588b0d080201442a08b0b1c220adc021405180160b9c581805113ea1b243688e170bae06ac12c820b15e20154572401b9706006c1738d2880370ff403e80070036015c69541119c620c442b782b0813709b404d408982da0222087c00501b504360018118821308ac70540cf81ae044a053c279014d018e0678063021d03c67fc810c81c3164c23b40b383323fe408a4049805a044a022cf4b01b100661bf81e31caa01140248e3b01e20adc07a8f85081e02cc2b7857f0032038416d8f148093012415d85691f0a042452f404586fe078c0fb8113049e0aec2b48f85081e011478787af042d033600580cd02220ad45f180030e1d044606680030225033622f82ab01aa088a04ac4a10199018e0c680628097012c04a406b809601aa087c04b0585042e0258aa48207012c79140ff8096243a07ec04b050103ee0258e1881d7012c4bc40df809622ba06cc04b1045033e025890c8197012c7a640c98096) (ReplayFast.packedGroup 6 0x3d2c005811306fe3aac387814f001207b40e581ff008a03140e48421022e1c040d6807a8043099c2bc8114803f22ec05482e7027e1392007c1df001d004612f89d7001e20fc00880e7048602742c7808700e20b343cb8457032e09ec11e8291101615bc03a8229034a07b4177862104b90046043809d107e0b343cb858f031201c422b81971002091c00f88351e56202c533811b0021007e04e858f010e062403884570a360474008c8b900164024417400f8032091c003800b0022006412f8e91059a003c25f801f13de1c3c70483770f420f14555830510fe0714759401f842a082c00d813915ae003421d89cf1c2e1b247308015938607140df8c96802300640cb82910ae215b4124825f00223a44166800f1ece06d40db811f002a39bc755800514f2005e433820b1db2008c009c0f501be031c01082a0802300640cb80e7052215bc114800b04160eda007c7f7001e187c3c6400f801e000412f87f6801f0a1408787f71dbe1fe44ee86570c9a030404e83070fe20b8c1ee87f30fea27b40bb40078582000c007802d000d003e05c8003057a0adc160806d1c76293454682c1057a000c05c8213002202dc71d899701b6317c7628e6f019e03bc10282b7002e003c7488197052237fc03b842b05ce0b74491801314ae012c01840139a2a36446f48de703023342008ce5708fe003e0588018800b0af4082836d01ae041c1c28005042a082c06a837f0712003c021801b034a015c0928013078a0e2c795813307320e6c01a80bd0362007c0ef81b7080600440128caf195a328c64d8cab192a0ff42a08295034625fa012c025097202bc6a14025820600c2008cd3500222e0c6508d3719c234b46938049091a0e0a00fc01903a61ecc6508cd71a51004e1d383b913ae16a475d800100c6292c07d86530cae183432681c9009200942108941116a1bc44a4400f87120354080820b042a001408380d7057a0414006800f0026089400f8385078a3cac010401380260e241c280f9026e0f14795839b017a008601087e7046a1ea2010c02104da223c11a80908043219445a400f87120354080820b000a041c1c280d7020a3b54007805706ee04941e2805b13ae02f480c400f81aa0854007801f93ae034c085400f800a041c1c28105057a2b5c25f81011daa00341c4821501ae0f140998edb00d22b8407a810301d6003c4e1401b808631ac00d81c31abe357467481811955006e6378c6318b606046384005870a085415a82e7000a036401c805d107d003e1368e7e8003003c125838900160002007c00f00a6006c0c4810c8037003c086800f11ce032c00f808b0842233c029801b00420db475c802911862aa436c86df0df619dc4b78299136e3e1480c84c90ade15dc27f84ad0966154c4744029801e233c473802100523ae2010c00f003e022c4738421119e006c01588d9004200cc10e81d9109200dc37f864d07563afc46f4037801e022c00f88e70036233c01588d9006604f422984511d06133c06584210e561ca427e84b3096a12bc7194033899e032c21086d90dbe1bec326812d09fa21bc25684b311d20d842ab8899074e1bc409588de8043133c06584210e561ca402988c3004201cc554815f007a00ec36c86df0d2e1bec2f08677062a13f404b896f095a12cc25a84af00be0a6c47485b90aae17d41dc82c911bd00ae00788e700a6007c045837f00561b6436f86fb0cee04b44379029136e28a4461402b801e239c045801f00362aa404f88c28053006c04f402180a6037446180630b49007e00780468037003c023800f003608bc55680e71542006400780ff1e960b5c180401b801e043447380cb0116108407f8019206e236400d835f119d006e00780ff206e236475f88df08d21be405f88ce801f3b7c045800f011a00cc014861f1c620e1c2b7856d009a006c010801e803701e400d851b06de0eac2aa86a5019a1a5c542888900a1008630f8079070a00a476f801b006601f41718e7701460c447ea8fff14961a9c35080510c4a1c1c26b809b014a098c01b400f801e38c42b882ab070a066400c830105b22a3450d8084801f0e14007802b0116008445f88bd03261eec2c78387118e1084267836f096613f451286ff076a19344f688c08043010400781930056022c22a830700ca02ac0108387009d00861d780610b1e1084267836f096613f40f086ff017619344f6812300410106018808a801f022c0078387009e231c1838030801f022c0078059008226dc07982af00ce0b7416d80ec80b3008402c88c080cf0ed4165856d07450106007808b008201640558067005612cc04584210b1e08d426884ff0dfe19dc512818b076a0a644b7802080830234460400f832600ac02087bb0106003c0888ffe801f21ac26884e90116003c210802b0b1e1a9437d80b509fd020e020802b03261eec1d6811d1c460c4472c86a10e0e22f404d84a51129010622a802b0a360e2c04584210326163c76f805901920194061808301c2110c22080410d4a1a8432686a30d1e1c1c0538067136e388c15682af01a2132c26683f30c5e0c441d6838b09d21ee40558fd50966026c1a58e5b0971034622a81cf04ee02ec0988fd5127101060c980650056146c045842109d2163c7ff83111c46019c07e827909a2010410083370155020e28d86df0db619340418fff025e))) (q (ReplayFast.packedGroup 4 0x3544eb8e6b0416292c0048e6f000a005a009c001059a002c000800f000609240cb8eab13ae40cc008800901e2004c0ce84bf05ce21fc034805504b20c1448040138002000c0cb82910ada003c8198eab001227bc0728a0701e215c4071811313ae09247358001001e00441738867002601a2000c0010712000c28a82150002000c056401183a60042004c1d3023d0006001801d057e0e1400080191486002407b820b024a2ab4116895100b62a32004c01d057e000c755801914860e140008aad01ce1c0470d81ad00f6002400f8134803b000c0058e6f022601fc0008019042a03541058261003a25b4035805d010200c4403401f803e0262000c00100420e1415a8003003200147a58215018e155c07a8031107d0086001800b1cde38ec00080d51672006410a820b12da09841628021022a006c0698807005d00860478088803b02cc1738a248003000c005804304b2007408982b506fe0db459c814f1d561c3c00080191e96008c08a89590042042401384ad041a22ec01287b3007e0312013c00b0226053c00480d3004e072c04940238016053c59c8063000203ec32986fb0c6e183400c8f4b0086096400e811306fe0db40ed8023095a083404a802501d6031418280cb0a02007c7c94025814234ac6a6806f19c627946524023834a) (q (ReplayFast.packedGroup 1 0x65c4eb800f00220a442b780050e16082c00d800d002a04e456b85410302223c0d38c67038a2b62002c001001e000c0cb82910ae215b42b780110026) (ReplayFast.packedGroup 0 0x1c00980d7001600041248013042a00040018e6b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21678 : (runProg 6 (evenMask 217) (s21678,get4 s21678 0) p21678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h76 h82 h84 h86 h88 h98 h104 h106
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106) u114 114)
  have u102 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106) u114 114)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have good : Claims4 f s21678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5243 u48 48) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1267 90),Z6440,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2546 49),Z7098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3462⟩,⟨⟨(R u79 Z343 79),(R Z5637 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6672,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u88 Z2892 88),(R Z7363 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3694⟩,⟨⟨(R u76 Z604 76),Z5825,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z2027 u104 104),Z6820,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3094,Z7604,Z3094,Z3094⟩,Z3864⟩,⟨⟨(R u79 Z754 79),(R Z6068 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u76 Z2278 76),(R Z6970 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3258 127),(R (R Z7715 u94 94) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4891⟩⟩,⟨⟨⟨Z88,(R Z5267 u84 84),Z88,Z88⟩,⟨Z1375,(R Z6524 u94 94),Z1375,Z1375⟩,⟨Z2665,(R Z7119 u94 94),Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u1 Z408 1),Z5681,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1787 u36 36),(R Z6704 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),(R (R Z7423 u85 85) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3733⟩,⟨⟨(R u15 Z631 15),(R Z5842 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2108,(R Z6838 u94 94),Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R Z7630 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4005⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6108,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2344,(R (R Z6989 u70 70) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z7731 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z5098 u48 48)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5310 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 Z1424 90),Z6599,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2755,(R (R Z7156 u104 104) u118 118),Z2755,Z2755⟩,Z3591⟩,⟨⟨(R u65 Z452 65),Z5727,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z6729 u70 70) u118 118),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R u90 Z2995 90),(R (R Z7461 u85 85) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3795⟩,⟨⟨Z688,(R Z5858 u48 48),Z688,Z688⟩,⟨Z2148,(R Z6889 u70 70),Z2148,Z2148⟩,⟨Z3195,Z7664,Z3195,Z3195⟩,Z4767⟩,⟨⟨Z979,(R Z6164 u118 118),Z979,Z979⟩,⟨(R u102 Z2389 102),(R (R Z7019 u70 70) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3351,(R Z7817 u118 118),Z3351,Z3351⟩,Z5145⟩⟩,⟨⟨⟨Z258,(R Z5503 u48 48),Z258,Z258⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6636 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 Z2846 127),(R (R Z7305 u85 85) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3645⟩,⟨⟨(R Z536 u12 12),Z5744,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1911,(R Z6777 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3057 127),(R Z7567 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3832⟩,⟨⟨(R u15 Z734 15),Z5968,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2229,(R (R Z6938 u70 70) u85 85),Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R Z7687 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4852 u106 106)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6286 u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2509 49),(R Z7057 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7839,Z3397,Z3397⟩,(R Z5183 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5251 u84 84) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6460,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u49 Z2598 49),Z7103,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨Z354,(R Z5643 u48 48),Z354,Z354⟩,⟨(R Z1628 u24 24),Z6680,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2914 49),(R Z7378 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3703⟩,⟨⟨(R u76 Z608 76),Z5829,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6825,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3109,(R Z7612 u104 104),Z3109,Z3109⟩,Z3874⟩,⟨⟨(R u15 Z760 15),(R Z6079 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6975 u70 70) u104 104),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3263 127),(R Z7719 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4899 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5295 u84 84) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1390,Z6571,Z1390,Z1390⟩,⟨(R Z2672 u36 36),(R Z7123 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3543⟩,⟨⟨(R u1 Z421 1),(R Z5690 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u100 Z1797 100),(R Z6712 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2958 113),(R Z7430 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3739⟩,⟨⟨(R u79 Z647 79),(R Z5846 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2128,(R Z6866 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3154 127),(R Z7635 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4537 u48 48)⟩,⟨⟨Z926,(R Z6126 u94 94),Z926,Z926⟩,⟨Z2354,(R Z7005 u70 70),Z2354,Z2354⟩,⟨(R u127 Z3300 127),(R Z7781 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R Z5123 u48 48)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5460 u48 48),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u90 Z1433 90),Z6611,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7160,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3603⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5731,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1885,Z6736,Z1885,Z1885⟩,⟨Z3018,(R (R Z7470 u85 85) u104 104),Z3018,Z3018⟩,Z3810⟩,⟨⟨Z694,(R Z5864 u48 48),Z694,Z694⟩,⟨(R Z2157 u34 34),(R Z6896 u70 70),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3200,(R Z7669 u104 104),Z3200,Z3200⟩,(R (R Z4780 u48 48) u84 84)⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z6242,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7024 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7823 u104 104),Z3357,Z3357⟩,Z5166⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5597,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1503,(R Z6644 u104 104),Z1503,Z1503⟩,⟨(R u127 Z2852 127),Z7331,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3661⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5749 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R Z6786 u85 85) u104 104),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,⟨Z3071,Z7575,Z3071,Z3071⟩,Z3841⟩,⟨⟨(R u79 Z742 79),Z6011,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2240,(R (R Z6943 u70 70) u85 85),Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R Z7701 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4856⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6316 u85 85),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2515 49),(R Z7070 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z7845,Z3412,Z3412⟩,(R Z5189 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5257 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z6505 u94 94) u104 104),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u113 Z2623 113),(R Z7107 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3514⟩,⟨⟨Z366,Z5650,Z366,Z366⟩,⟨(R Z1655 u94 94),Z6688,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2927 49),Z7391,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3713⟩,⟨⟨(R u76 Z614 76),(R Z5833 u48 48),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z2083,(R Z6830 u94 94),Z2083,Z2083⟩,⟨Z3119,(R (R Z7616 u104 104) u118 118),Z3119,Z3119⟩,Z3879⟩,⟨⟨(R u79 Z787 79),(R Z6088 u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2317,(R Z6979 u70 70),Z2317,Z2317⟩,⟨(R u63 Z3268 63),(R Z7723 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5300 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1399,Z6583,Z1399,Z1399⟩,⟨(R u100 Z2690 100),Z7137,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3560⟩,⟨⟨(R u65 Z434 65),Z5696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1808,(R Z6719 u70 70),Z1808,Z1808⟩,⟨Z2971,(R (R Z7436 u85 85) u94 94),Z2971,Z2971⟩,Z3763⟩,⟨⟨(R u79 Z658 79),(R Z5850 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6876 u118 118),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3165 127),(R Z7639 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4661 u106 106)⟩,⟨⟨Z962,Z6140,Z962,Z962⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7009 u70 70) u104 104),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3319,(R Z7796 u118 118),Z3319,Z3319⟩,(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5488 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z6620,Z1452,Z1452⟩,⟨(R u63 Z2808 63),Z7166,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3615⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5735 u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1896 u38 38),Z6745,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7479 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3816⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5870 u48 48),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2191,(R Z6920 u70 70),Z2191,Z2191⟩,⟨(R Z3224 u118 118),Z7677,(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4826⟩,⟨⟨(R Z1048 u22 22),(R Z6250 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7030 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3373,(R Z7827 u104 104),Z3373,Z3373⟩,(R Z5172 u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5605,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6649 u104 104),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2870,Z7342,Z2870,Z2870⟩,Z3670⟩,⟨⟨(R u79 Z556 79),(R Z5817 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1989,Z6806,Z1989,Z1989⟩,⟨Z3085,(R Z7583 u94 94),Z3085,Z3085⟩,Z3847⟩,⟨⟨(R u79 Z746 79),(R Z6023 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6960 u70 70) u94 94),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z7705 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4880⟩,⟨⟨Z1254,(R Z6331 u85 85),Z1254,Z1254⟩,⟨(R u49 Z2522 49),(R (R Z7075 u85 85) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3418,(R Z7849 u118 118),Z3418,Z3418⟩,(R Z5214 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z5263 u84 84),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1341,(R Z6519 u94 94),Z1341,Z1341⟩,⟨(R u113 Z2635 113),Z7114,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3522⟩,⟨⟨(R Z378 u24 24),(R Z5659 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1765,(R Z6696 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R Z7397 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3722⟩,⟨⟨Z618,(R Z5838 u106 106),Z618,Z618⟩,⟨Z2099,(R Z6834 u94 94),Z2099,Z2099⟩,⟨Z3123,(R Z7625 u118 118),Z3123,Z3123⟩,Z3883⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6096 u70 70) u118 118),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2328,(R (R Z6984 u70 70) u94 94),Z2328,Z2328⟩,⟨(R u127 Z3291 127),(R Z7727 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z5070 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5305 u84 84),Z141,Z141⟩,⟨(R (R Z1418 u12 12) u26 26),Z6591,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2706 49),(R Z7150 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3578⟩,⟨⟨(R u65 Z446 65),Z5706,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z6724 u70 70) u104 104),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R Z2988 u26 26),(R (R Z7441 u85 85) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3773⟩,⟨⟨Z671,Z5854,Z671,Z671⟩,⟨Z2140,Z6882,Z2140,Z2140⟩,⟨Z3186,(R Z7653 u104 104),Z3186,Z3186⟩,Z4757⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6152,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z2382 102),(R Z7015 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3325,(R Z7802 u104 104),Z3325,Z3325⟩,Z5137⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5492 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1456,(R Z6631 u104 104),Z1456,Z1456⟩,⟨(R u63 Z2826 63),(R Z7172 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3619⟩,⟨⟨Z512,(R Z5739 u48 48),Z512,Z512⟩,⟨(R u102 Z1901 102),Z6766,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3049 127),(R Z7485 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3828⟩,⟨⟨(R u15 Z728 15),(R Z5911 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2210,(R Z6929 u70 70),Z2210,Z2210⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7683 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,Z4838⟩,⟨⟨(R u88 Z1161 88),Z6275,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2502 u104 104),(R (R Z7034 u70 70) u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R Z7831 u104 104),Z3380,Z3380⟩,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5633 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6660,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2882 u24 24),(R Z7349 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3688⟩,⟨⟨(R u76 Z599 76),(R Z5821 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z2016,Z6814,Z2016,Z2016⟩,⟨Z3089,(R Z7587 u94 94),Z3089,Z3089⟩,Z3858⟩,⟨⟨(R u79 Z750 79),(R Z6032 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z2273 100),(R Z6966 u70 70),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3254 127),(R Z7711 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4886 u106 106)⟩,⟨⟨(R Z1260 u26 26),Z6416,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z7080 u85 85) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452,(R Z5221 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5244 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1268 90),(R Z6444 u118 118),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2594,Z7099,Z2594,Z2594⟩,Z3463⟩,⟨⟨(R u79 Z344 79),Z5638,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6675,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u88 Z2903 88),(R Z7368 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3696⟩,⟨⟨(R u76 Z605 76),Z5826,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z2028 u104 104),Z6821,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3095,(R Z7605 u104 104),Z3095,Z3095⟩,Z3866⟩,⟨⟨(R u79 Z755 79),(R Z6072 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z2285 100),(R (R Z6971 u70 70) u94 94),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3259 127),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4894 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5288 u48 48) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,(R (R Z6528 u94 94) u118 118),Z1376,Z1376⟩,⟨(R Z2668 u36 36),(R Z7120 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3539⟩,⟨⟨(R u1 Z414 1),(R Z5683 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1788 u36 36),Z6707,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7426 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩,⟨⟨(R u15 Z634 15),(R (R Z5843 u48 48) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2121,(R Z6854 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3151 127),Z7631,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4007⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6112 u85 85),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2345,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3296 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z5115⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5311 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u76 Z1426 76),Z6600,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2764,(R Z7157 u104 104),Z2764,Z2764⟩,Z3598⟩,⟨⟨Z455,(R Z5728 u48 48),Z455,Z455⟩,⟨(R u100 Z1864 100),(R Z6730 u70 70),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u90 Z2998 90),(R Z7465 u85 85),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3797⟩,⟨⟨Z689,(R Z5859 u48 48),Z689,Z689⟩,⟨Z2149,(R (R Z6890 u70 70) u94 94),Z2149,Z2149⟩,⟨Z3196,Z7666,Z3196,Z3196⟩,(R Z4769 u84 84)⟩,⟨⟨Z980,Z6167,Z980,Z980⟩,⟨(R u102 Z2394 102),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3352,(R Z7818 u104 104),Z3352,Z3352⟩,Z5146⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5504 u48 48),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6639 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 Z2847 127),Z7320,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3647⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5746,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1917,Z6778,Z1917,Z1917⟩,⟨(R u127 Z3061 127),(R Z7571 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3835⟩,⟨⟨(R u15 Z735 15),Z5996,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2236,(R (R (R Z6939 u70 70) u85 85) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3238 63),(R Z7697 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4853⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6288 u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2510 49),Z7064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,Z7841,Z3399,Z3399⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5254 u48 48) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6467 u104 104),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2610 49),Z7104,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3508⟩,⟨⟨Z357,(R Z5647 u48 48),Z357,Z357⟩,⟨Z1629,(R Z6683 u118 118),Z1629,Z1629⟩,⟨(R u49 Z2920 49),(R Z7380 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3704⟩,⟨⟨(R u76 Z611 76),Z5830,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6826,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3110,(R Z7613 u104 104),Z3110,Z3110⟩,Z3875⟩,⟨⟨(R u15 Z761 15),(R Z6080 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2295,(R Z6976 u70 70),Z2295,Z2295⟩,⟨Z3264,(R Z7720 u94 94),Z3264,Z3264⟩,(R Z4900 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5296 u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1392,(R Z6575 u104 104),Z1392,Z1392⟩,⟨(R Z2673 u36 36),(R Z7125 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3553⟩,⟨⟨(R u1 Z423 1),(R Z5692 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u100 Z1798 100),(R Z6713 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2961,(R Z7431 u85 85),Z2961,Z2961⟩,Z3741⟩,⟨⟨(R u79 Z648 79),(R (R Z5847 u48 48) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z6867 u104 104) u118 118),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4539 u48 48)⟩,⟨⟨Z941,Z6135,Z941,Z941⟩,⟨Z2355,(R Z7006 u70 70),Z2355,Z2355⟩,⟨Z3316,Z7790,Z3316,Z3316⟩,Z5125⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5461,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6612,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7162,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3604⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5732 u106 106),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1892 u38 38),(R Z6737 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3019 63),(R (R Z7471 u85 85) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3811⟩,⟨⟨Z695,(R Z5865 u48 48),Z695,Z695⟩,⟨(R Z2161 u34 34),(R Z6898 u70 70),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3201,(R Z7670 u104 104),Z3201,Z3201⟩,(R Z4781 u84 84)⟩,⟨⟨(R Z995 u24 24),Z6244,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7027 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7824 u104 104),Z3359,Z3359⟩,Z5167⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5600,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1504,(R (R Z6645 u104 104) u118 118),Z1504,Z1504⟩,⟨Z2859,(R Z7332 u94 94),Z2859,Z2859⟩,Z3663⟩,⟨⟨(R u79 Z550 79),Z5750,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1978,(R Z6790 u85 85),Z1978,Z1978⟩,⟨Z3073,Z7577,Z3073,Z3073⟩,Z3842⟩,⟨⟨(R u79 Z743 79),Z6015,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2241,(R (R (R Z6944 u70 70) u85 85) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z7702 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4857⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6323 u85 85) u104 104),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u49 Z2517 49),(R (R Z7071 u85 85) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3413,(R Z7846 u118 118),Z3413,Z3413⟩,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5260 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z6507 u94 94) u104 104),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u113 Z2624 113),Z7109,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨Z371,Z5652,Z371,Z371⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6691,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2930 49),Z7392,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3716⟩,⟨⟨(R u76 Z615 76),(R Z5834 u48 48),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z2084,(R Z6831 u94 94),Z2084,Z2084⟩,⟨Z3120,(R Z7617 u104 104),Z3120,Z3120⟩,Z3880⟩,⟨⟨(R u79 Z788 79),(R Z6091 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2318,(R (R Z6980 u70 70) u118 118),Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R Z7724 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5301 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,Z6584,Z1401,Z1401⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z7143 u118 118),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3561⟩,⟨⟨(R u65 Z437 65),(R Z5702 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1817 u97 97),(R (R Z6720 u70 70) u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2977,(R (R (R Z7437 u85 85) u94 94) u104 104),Z2977,Z2977⟩,Z3765⟩,⟨⟨(R u79 Z659 79),(R Z5851 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2135 u97 97),Z6878,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3166 127),(R Z7640 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4663 u106 106)⟩,⟨⟨Z963,(R Z6143 u104 104),Z963,Z963⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z7011 u70 70),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3320,(R Z7798 u104 104),Z3320,Z3320⟩,(R Z5134 u48 48)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5489 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1453,(R Z6623 u118 118),Z1453,Z1453⟩,⟨(R u63 Z2811 63),(R Z7168 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3616⟩,⟨⟨(R u76 Z486 76),(R Z5736 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1897,(R Z6746 u118 118),Z1897,Z1897⟩,⟨(R u63 Z3030 63),(R Z7480 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3817⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5871 u48 48),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2193,(R (R Z6921 u70 70) u94 94),Z2193,Z2193⟩,⟨(R (R Z3225 u94 94) u118 118),Z7679,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4827⟩,⟨⟨Z1129,(R Z6252 u94 94),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7031 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R (R Z7828 u104 104) u118 118),Z3375,Z3375⟩,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5606,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6651 u104 104),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2871,(R Z7344 u94 94),Z2871,Z2871⟩,Z3680⟩,⟨⟨(R u79 Z557 79),(R Z5818 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2001,(R Z6807 u94 94),Z2001,Z2001⟩,⟨Z3086,(R Z7584 u94 94),Z3086,Z3086⟩,Z3848⟩,⟨⟨(R u79 Z747 79),Z6027,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6962 u70 70),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3251 127),(R Z7707 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4883 u106 106)⟩,⟨⟨(R Z1256 u26 26),(R Z6336 u85 85),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2524 49),(R Z7077 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7850,Z3420,Z3420⟩,(R Z5216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5264 u48 48) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,(R Z6520 u94 94),Z1343,Z1343⟩,⟨(R u113 Z2636 113),Z7115,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨(R Z379 u24 24),Z5660,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1782,Z6699,Z1782,Z1782⟩,⟨(R u113 Z2943 113),(R Z7411 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3725⟩,⟨⟨(R u15 Z621 15),(R (R Z5839 u48 48) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2102,(R Z6835 u94 94),Z2102,Z2102⟩,⟨(R u63 Z3127 63),Z7626,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3884⟩,⟨⟨(R u79 Z793 79),(R Z6099 u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2330,(R (R (R Z6985 u70 70) u94 94) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3292 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z147,(R (R Z5307 u48 48) u84 84),Z147,Z147⟩,⟨(R (R Z1420 u12 12) u26 26),Z6592,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u49 Z2707 49),(R Z7153 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3585⟩,⟨⟨(R u65 Z447 65),Z5707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 Z1854 100),(R Z6726 u70 70),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2989 u26 26),(R (R Z7443 u85 85) u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3774⟩,⟨⟨Z676,Z5855,Z676,Z676⟩,⟨Z2142,(R Z6883 u118 118),Z2142,Z2142⟩,⟨Z3190,Z7659,Z3190,Z3190⟩,(R Z4761 u106 106)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6156,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z2383 102),(R (R Z7016 u70 70) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3326,Z7811,Z3326,Z3326⟩,Z5140⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5493 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,(R Z6632 u104 104),Z1465,Z1465⟩,⟨(R u127 Z2834 127),(R Z7295 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3620⟩,⟨⟨(R u15 Z525 15),Z5740,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 Z1905 102),(R Z6768 u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3050 127),(R (R Z7486 u85 85) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3829⟩,⟨⟨(R u15 Z730 15),Z5942,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2212,(R (R Z6930 u70 70) u118 118),Z2212,Z2212⟩,⟨(R u63 Z3232 63),Z7684,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4845 u48 48)⟩,⟨⟨(R u88 Z1162 88),Z6276,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2503,(R Z7035 u70 70),Z2503,Z2503⟩,⟨Z3392,(R (R Z7832 u104 104) u118 118),Z3392,Z3392⟩,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z5634 u48 48) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6663,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2883 u24 24),(R Z7350 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3689⟩,⟨⟨(R u76 Z601 76),(R Z5822 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z2022,(R Z6816 u118 118),Z2022,Z2022⟩,⟨Z3091,(R Z7598 u104 104),Z3091,Z3091⟩,Z3860⟩,⟨⟨(R u79 Z751 79),(R Z6038 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u76 Z2275 76),(R Z6967 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3255 127),(R (R Z7712 u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4887 u106 106)⟩,⟨⟨(R u90 Z1262 90),(R Z6424 u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z7081 u85 85),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3456,(R Z5235 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5246 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1271 90),Z6447,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2595 49),(R Z7100 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3465⟩,⟨⟨(R u79 Z346 79),(R Z5639 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1606,Z6676,Z1606,Z1606⟩,⟨(R (R Z2906 u104 104) u118 118),Z7369,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3697⟩,⟨⟨(R u76 Z606 76),Z5827,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z2029,(R Z6822 u104 104),Z2029,Z2029⟩,⟨Z3096,Z7609,Z3096,Z3096⟩,Z3868⟩,⟨⟨(R u79 Z757 79),(R (R Z6075 u70 70) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6973 u70 70),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u127 Z3260 127),(R (R Z7717 u94 94) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4895⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5290 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1388,(R Z6531 u94 94),Z1388,Z1388⟩,⟨(R Z2670 u36 36),(R (R Z7121 u94 94) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3540⟩,⟨⟨(R u1 Z415 1),(R Z5688 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1789 u36 36),Z6708,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),(R (R Z7427 u85 85) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3737⟩,⟨⟨(R u79 Z645 79),(R Z5844 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2122,(R Z6861 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z7632 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4023 u106 106)⟩,⟨⟨Z917,Z6117,Z917,Z917⟩,⟨Z2347,(R (R Z6991 u70 70) u94 94),Z2347,Z2347⟩,⟨(R u127 Z3297 127),(R Z7777 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z5116⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5312 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u76 Z1430 76),(R Z6603 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2774 u38 38),Z7158,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3601⟩,⟨⟨Z459,Z5729,Z459,Z459⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6733 u85 85),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u90 Z3004 90),(R Z7467 u85 85),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3799⟩,⟨⟨Z690,Z5860,Z690,Z690⟩,⟨Z2152,(R Z6893 u70 70),Z2152,Z2152⟩,⟨Z3197,(R Z7667 u104 104),Z3197,Z3197⟩,(R Z4771 u84 84)⟩,⟨⟨Z990,Z6168,Z990,Z990⟩,⟨(R Z2397 u106 106),(R (R Z7021 u70 70) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3353,(R Z7819 u104 104),Z3353,Z3353⟩,Z5147⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5594 u48 48),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1496 u94 94),(R Z6640 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 Z2849 127),(R Z7325 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3649⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5747 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1923 u97 97),(R Z6781 u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3062 127),Z7573,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3837⟩,⟨⟨(R u15 Z737 15),(R Z6003 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2237,(R (R Z6941 u70 70) u85 85),Z2237,Z2237⟩,⟨(R u63 Z3239 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4854⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6290,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2511 49),(R Z7066 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3403,(R Z7842 u118 118),Z3403,Z3403⟩,(R Z5187 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5255 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6480,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u113 Z2621 113),(R Z7105 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩,⟨⟨Z360,(R Z5648 u48 48),Z360,Z360⟩,⟨(R Z1630 u24 24),(R Z6684 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2921 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3707⟩,⟨⟨(R u76 Z612 76),Z5831,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6827 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3113,(R Z7614 u104 104),Z3113,Z3113⟩,Z3876⟩,⟨⟨(R u15 Z766 15),(R Z6083 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2300,(R Z6977 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3265 63),(R (R Z7721 u94 94) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5297 u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R Z6576 u104 104),Z1393,Z1393⟩,⟨(R u100 Z2679 100),(R (R Z7126 u94 94) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3557⟩,⟨⟨(R u1 Z426 1),Z5693,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1799 100),(R Z6715 u70 70),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2965,(R (R Z7432 u85 85) u118 118),Z2965,Z2965⟩,Z3746⟩,⟨⟨(R u79 Z656 79),(R (R Z5848 u48 48) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6868 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7637 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4621 u106 106)⟩,⟨⟨Z960,Z6136,Z960,Z960⟩,⟨Z2358,(R (R Z7007 u70 70) u118 118),Z2358,Z2358⟩,⟨Z3317,(R Z7794 u118 118),Z3317,Z3317⟩,Z5126⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z1439 76),Z6615,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7163,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3613⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5733 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1893 u38 38),(R Z6741 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3023 63),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3813⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5866,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2162 u34 34),(R (R Z6899 u70 70) u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3209,(R (R Z7671 u104 104) u118 118),Z3209,Z3209⟩,(R Z4782 u84 84)⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z6246,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7028 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3363,(R (R Z7825 u104 104) u118 118),Z3363,Z3363⟩,(R Z5168 u48 48)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5601 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1510,(R (R Z6647 u104 104) u118 118),Z1510,Z1510⟩,⟨Z2860,(R Z7336 u104 104),Z2860,Z2860⟩,Z3665⟩,⟨⟨(R u79 Z551 79),Z5751,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1980,(R (R Z6791 u85 85) u118 118),Z1980,Z1980⟩,⟨Z3080,(R Z7580 u94 94),Z3080,Z3080⟩,Z3843⟩,⟨⟨(R u79 Z744 79),Z6019,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2242,(R (R Z6945 u70 70) u85 85),Z2242,Z2242⟩,⟨(R u127 Z3248 127),(R (R Z7703 u94 94) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4858⟩,⟨⟨Z1235,(R (R Z6324 u85 85) u104 104),Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z7073 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3415,Z7847,Z3415,Z3415⟩,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5261 u84 84) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z6508 u94 94) u104 104),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u113 Z2633 113),(R Z7111 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3519⟩,⟨⟨(R Z376 u24 24),Z5655,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7395 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3718⟩,⟨⟨(R u76 Z616 76),Z5835,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z2087,(R (R Z6832 u94 94) u104 104),Z2087,Z2087⟩,⟨Z3121,Z7623,Z3121,Z3121⟩,Z3881⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6092 u70 70),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2319,(R Z6981 u70 70),Z2319,Z2319⟩,⟨(R u63 Z3271 63),(R (R Z7725 u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z5066 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5303 u48 48) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,Z6587,Z1403,Z1403⟩,⟨Z2700,Z7144,Z2700,Z2700⟩,Z3572⟩,⟨⟨(R u65 Z440 65),(R Z5703 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z6722 u70 70),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2979,(R (R Z7439 u85 85) u94 94),Z2979,Z2979⟩,Z3767⟩,⟨⟨(R u79 Z660 79),(R Z5852 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2137,(R Z6879 u118 118),Z2137,Z2137⟩,⟨Z3175,(R (R Z7641 u94 94) u118 118),Z3175,Z3175⟩,(R Z4665 u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6144 u104 104),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u102 Z2376 102),(R Z7013 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3321,(R Z7800 u104 104),Z3321,Z3321⟩,Z5135⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5490 u48 48) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1454,Z6627,Z1454,Z1454⟩,⟨(R u63 Z2814 63),(R Z7170 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3617⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5737 u106 106),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u102 Z1899 102),Z6747,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3037 63),(R Z7482 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3823⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5895 u85 85),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2203,(R (R Z6925 u70 70) u104 104),Z2203,Z2203⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7680 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,(R Z4834 u48 48)⟩,⟨⟨(R Z1153 u24 24),Z6260,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7032 u70 70) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,(R Z7829 u104 104),Z3376,Z3376⟩,(R (R Z5174 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5607,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6652 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2873,(R (R Z7346 u94 94) u104 104),Z2873,Z2873⟩,Z3682⟩,⟨⟨(R u76 Z593 76),(R (R Z5819 u48 48) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z2002,Z6810,Z2002,Z2002⟩,⟨Z3087,(R Z7585 u94 94),Z3087,Z3087⟩,Z3849⟩,⟨⟨(R u79 Z748 79),Z6028,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6963 u70 70),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3252 127),(R Z7709 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4884 u106 106)⟩,⟨⟨(R Z1257 u26 26),(R (R Z6344 u85 85) u118 118),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2530 113),(R Z7078 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3425,(R Z7851 u118 118),Z3425,Z3425⟩,(R Z5217 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5265 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1364,(R Z6521 u94 94),Z1364,Z1364⟩,⟨Z2645,(R Z7116 u118 118),Z2645,Z2645⟩,Z3525⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5661,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1785,Z6700,Z1785,Z1785⟩,⟨(R u113 Z2946 113),(R (R Z7416 u85 85) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3726⟩,⟨⟨(R u15 Z622 15),(R Z5840 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2104,(R Z6836 u94 94),Z2104,Z2104⟩,⟨(R u63 Z3128 63),Z7627,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z3885⟩,⟨⟨(R u79 Z794 79),(R Z6100 u70 70),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2342,(R (R Z6987 u70 70) u94 94),Z2342,Z2342⟩,⟨(R u127 Z3293 127),(R Z7729 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z153,(R (R Z5308 u48 48) u84 84),Z153,Z153⟩,⟨(R u90 Z1421 90),(R Z6595 u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2719 49),(R Z7154 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3587⟩,⟨⟨(R u65 Z449 65),(R Z5725 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z6727 u70 70),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R Z2990 u26 26),(R (R Z7454 u85 85) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3793⟩,⟨⟨Z682,Z5856,Z682,Z682⟩,⟨Z2143,(R (R Z6886 u70 70) u85 85),Z2143,Z2143⟩,⟨Z3192,(R Z7660 u104 104),Z3192,Z3192⟩,(R Z4764 u48 48)⟩,⟨⟨(R Z969 u81 81),Z6159,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2384,(R (R Z7017 u70 70) u104 104),Z2384,Z2384⟩,⟨Z3327,(R Z7815 u118 118),Z3327,Z3327⟩,(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5495 u48 48),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1470,(R Z6633 u104 104),Z1470,Z1470⟩,⟨(R u127 Z2837 127),(R (R Z7300 u85 85) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩,⟨⟨(R u15 Z530 15),Z5742,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u102 Z1906 102),(R Z6772 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3051 127),(R Z7487 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3830⟩,⟨⟨(R u15 Z731 15),Z5959,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2215,(R (R Z6934 u70 70) u85 85),Z2215,Z2215⟩,⟨(R u63 Z3233 63),(R Z7685 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4846⟩,⟨⟨(R Z1181 u85 85),Z6280,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2504 u104 104),(R (R Z7036 u70 70) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,Z7833,Z3394,Z3394⟩,Z5178⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5635 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6664,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2884 u24 24),(R (R Z7351 u94 94) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3690⟩,⟨⟨(R u76 Z602 76),Z5823,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z2024 u104 104),Z6817,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3092,Z7602,Z3092,Z3092⟩,Z3861⟩,⟨⟨(R u79 Z752 79),(R Z6040 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z2276 100),(R Z6968 u70 70),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3256 127),(R (R Z7713 u94 94) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4888 u106 106)⟩,⟨⟨(R u90 Z1264 90),Z6428,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2542 49),Z7095,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458,(R Z5236 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5247 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1287 u81 81),Z6448,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2597 49),Z7102,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨Z353,Z5640,Z353,Z353⟩,⟨Z1622,Z6679,Z1622,Z1622⟩,⟨Z2912,(R Z7375 u118 118),Z2912,Z2912⟩,Z3699⟩,⟨⟨(R u76 Z607 76),(R Z5828 u48 48),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z2040,Z6824,Z2040,Z2040⟩,⟨Z3100,(R Z7610 u118 118),Z3100,Z3100⟩,Z3873⟩,⟨⟨Z758,(R (R Z6076 u70 70) u104 104),Z758,Z758⟩,⟨(R u76 Z2287 76),(R Z6974 u70 70),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3261 127),(R Z7718 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4898 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1389,(R Z6532 u94 94),Z1389,Z1389⟩,⟨(R Z2671 u36 36),(R Z7122 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3542⟩,⟨⟨(R u1 Z420 1),(R (R Z5689 u48 48) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u100 Z1796 100),(R Z6711 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2956 113),(R Z7429 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3738⟩,⟨⟨(R u79 Z646 79),(R Z5845 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2125,(R Z6864 u104 104),Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R Z7634 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4225 u84 84) u106 106)⟩,⟨⟨Z922,Z6119,Z922,Z922⟩,⟨Z2348,(R (R Z7002 u70 70) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3298 127),(R (R Z7780 u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5457 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6604 u104 104),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2775 u22 22),Z7159,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3602⟩,⟨⟨Z466,Z5730,Z466,Z466⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z7469 u85 85) u104 104),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3800⟩,⟨⟨Z691,(R Z5863 u48 48),Z691,Z691⟩,⟨Z2155,(R (R Z6894 u70 70) u104 104),Z2155,Z2155⟩,⟨Z3198,(R Z7668 u104 104),Z3198,Z3198⟩,(R Z4773 u84 84)⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z6234 u85 85),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2401,(R Z7022 u70 70),Z2401,Z2401⟩,⟨Z3355,(R Z7822 u104 104),Z3355,Z3355⟩,(R Z5165 u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5595,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6643 u104 104),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 Z2850 127),Z7329,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3651⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5748 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R Z6782 u85 85) u94 94),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u127 Z3063 127),Z7574,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3840⟩,⟨⟨(R u15 Z741 15),Z6007,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2238,(R (R Z6942 u70 70) u85 85),Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R Z7700 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4855 u48 48)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6292,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2514 49),(R Z7069 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3408,(R Z7844 u118 118),Z3408,Z3408⟩,(R Z5188 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5256 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z1324 90),(R Z6500 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2622 113),Z7106,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3512⟩,⟨⟨Z364,(R Z5649 u48 48),Z364,Z364⟩,⟨(R Z1631 u24 24),Z6687,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2926 49),(R Z7382 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3710⟩,⟨⟨(R u76 Z613 76),(R Z5832 u48 48),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6828,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z3118,(R Z7615 u104 104),Z3118,Z3118⟩,Z3878⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6084 u70 70),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2316,(R Z6978 u70 70),Z2316,Z2316⟩,⟨(R u63 Z3266 63),(R Z7722 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5299 u48 48) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,Z6580,Z1394,Z1394⟩,⟨(R u100 Z2681 100),(R Z7127 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3559⟩,⟨⟨Z429,(R Z5694 u48 48),Z429,Z429⟩,⟨(R u100 Z1800 100),(R Z6718 u70 70),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2968,(R Z7433 u85 85),Z2968,Z2968⟩,Z3756⟩,⟨⟨(R u79 Z657 79),(R (R Z5849 u48 48) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6873,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7638 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4637⟩,⟨⟨Z961,Z6139,Z961,Z961⟩,⟨Z2367,(R Z7008 u70 70),Z2367,Z2367⟩,⟨Z3318,Z7795,Z3318,Z3318⟩,Z5127⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5481 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,Z6619,Z1447,Z1447⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7165 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3614⟩,⟨⟨(R Z484 u26 26),(R (R Z5734 u48 48) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1894 u38 38),Z6744,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),(R (R Z7473 u85 85) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3814⟩,⟨⟨(R Z720 u94 94),(R Z5869 u48 48),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2189,(R Z6900 u70 70),Z2189,Z2189⟩,⟨Z3215,(R Z7672 u104 104),Z3215,Z3215⟩,(R Z4806 u106 106)⟩,⟨⟨(R Z1046 u22 22),Z6248,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7029 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3372,(R Z7826 u104 104),Z3372,Z3372⟩,Z5170⟩⟩,⟨⟨⟨Z300,(R Z5604 u48 48),Z300,Z300⟩,⟨Z1516,(R (R Z6648 u104 104) u118 118),Z1516,Z1516⟩,⟨Z2862,(R Z7341 u118 118),Z2862,Z2862⟩,Z3668⟩,⟨⟨(R u79 Z555 79),Z5752,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1981,(R Z6792 u85 85),Z1981,Z1981⟩,⟨Z3082,(R (R Z7581 u94 94) u104 104),Z3082,Z3082⟩,Z3845⟩,⟨⟨(R u79 Z745 79),Z6020,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2245,(R Z6959 u70 70),Z2245,Z2245⟩,⟨(R u127 Z3249 127),(R Z7704 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4876 u106 106)⟩,⟨⟨Z1248,(R Z6328 u85 85),Z1248,Z1248⟩,⟨(R u49 Z2519 49),(R Z7074 u85 85),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3417,(R Z7848 u118 118),Z3417,Z3417⟩,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5262 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z6512 u94 94),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2634 113),Z7113,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩,⟨⟨(R Z377 u24 24),(R Z5656 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6695 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2935,Z7396,Z2935,Z2935⟩,Z3719⟩,⟨⟨(R u76 Z617 76),Z5837,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z2095,(R Z6833 u94 94),Z2095,Z2095⟩,⟨Z3122,Z7624,Z3122,Z3122⟩,Z3882⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z6095 u70 70) u118 118),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2327,(R (R Z6983 u70 70) u94 94),Z2327,Z2327⟩,⟨(R u63 Z3273 63),(R Z7726 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z5069 u48 48) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5304 u84 84),Z139,Z139⟩,⟨Z1412,Z6588,Z1412,Z1412⟩,⟨(R u49 Z2701 49),Z7149,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3575⟩,⟨⟨(R u65 Z441 65),(R Z5704 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z6723 u70 70),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R Z2987 u26 26),(R (R Z7440 u85 85) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3771⟩,⟨⟨Z669,(R Z5853 u48 48),Z669,Z669⟩,⟨Z2139,(R Z6881 u118 118),Z2139,Z2139⟩,⟨Z3177,(R Z7642 u94 94),Z3177,Z3177⟩,Z4756⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6148,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2377,(R (R Z7014 u70 70) u118 118),Z2377,Z2377⟩,⟨Z3324,(R (R Z7801 u104 104) u118 118),Z3324,Z3324⟩,Z5136⟩⟩,⟨⟨⟨Z218,(R Z5491 u106 106),Z218,Z218⟩,⟨Z1455,Z6628,Z1455,Z1455⟩,⟨(R u63 Z2815 63),Z7171,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3618⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5738,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u102 Z1900 102),(R Z6764 u85 85),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3045 127),(R Z7483 u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3826⟩,⟨⟨(R u15 Z727 15),Z5903,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2204,(R Z6928 u70 70),Z2204,Z2204⟩,⟨(R (R Z3228 u94 94) u118 118),Z7681,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,Z4836⟩,⟨⟨(R Z1154 u24 24),Z6272,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2501 u104 104),(R Z7033 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,(R (R Z7830 u104 104) u118 118),Z3378,Z3378⟩,(R Z5175 u106 106)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5630,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6656,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2881 u24 24),(R Z7348 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3686⟩,⟨⟨(R u76 Z595 76),(R Z5820 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z2015,(R Z6811 u104 104),Z2015,Z2015⟩,⟨Z3088,(R (R Z7586 u94 94) u118 118),Z3088,Z3088⟩,Z3854⟩,⟨⟨(R u79 Z749 79),(R Z6031 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z6964 u70 70) u104 104),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3253 127),(R (R Z7710 u94 94) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4885 u48 48) u106 106)⟩,⟨⟨(R Z1259 u26 26),(R Z6348 u85 85),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),(R Z7079 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z7852 u118 118),Z3451,Z3451⟩,(R (R Z5218 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5266 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1366,(R Z6523 u94 94),Z1366,Z1366⟩,⟨Z2647,Z7117,Z2647,Z2647⟩,Z3536⟩,⟨⟨Z406,Z5662,Z406,Z406⟩,⟨(R Z1786 u36 36),(R Z6703 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7422 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3727⟩,⟨⟨(R u15 Z630 15),(R Z5841 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2107,(R (R Z6837 u94 94) u118 118),Z2107,Z2107⟩,⟨(R u63 Z3137 63),(R Z7628 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6106,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2343,(R (R Z6988 u70 70) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3294 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z5095 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5309 u48 48) u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6596 u118 118),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7155 u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3589⟩,⟨⟨(R u65 Z450 65),Z5726,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R Z6728 u70 70),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R Z2991 u26 26),(R Z7458 u85 85),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3794⟩,⟨⟨Z683,(R Z5857 u48 48),Z683,Z683⟩,⟨Z2146,(R Z6888 u70 70),Z2146,Z2146⟩,⟨Z3194,Z7662,Z3194,Z3194⟩,Z4766⟩,⟨⟨Z978,Z6160,Z978,Z978⟩,⟨(R u102 Z2388 102),(R (R Z7018 u70 70) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3328,Z7816,Z3328,Z3328⟩,(R Z5144 u48 48)⟩⟩,⟨⟨⟨Z249,(R Z5499 u48 48),Z249,Z249⟩,⟨Z1471,(R Z6635 u104 104),Z1471,Z1471⟩,⟨(R u127 Z2840 127),(R Z7304 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩,⟨⟨(R u15 Z531 15),(R Z5743 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1907 102),Z6775,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3056 127),(R (R Z7488 u85 85) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3831⟩,⟨⟨(R u15 Z732 15),Z5960,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2217,(R (R Z6937 u70 70) u85 85),Z2217,Z2217⟩,⟨(R u63 Z3234 63),Z7686,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4848⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6283,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2505 u104 104),Z7055,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,Z7836,Z3395,Z3395⟩,(R Z5179 u48 48)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5636 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6671,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2885 u24 24),(R Z7352 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3691⟩,⟨⟨(R u76 Z603 76),(R Z5824 u48 48),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z2025 u104 104),(R Z6818 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3093,(R Z7603 u118 118),Z3093,Z3093⟩,Z3863⟩,⟨⟨(R u79 Z753 79),(R Z6056 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6969 u70 70) u118 118),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3257 127),(R (R Z7714 u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4890 u48 48)⟩,⟨⟨(R u90 Z1265 90),Z6436,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2543 49),(R Z7096 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460,(R (R Z5240 u84 84) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21678 ok21678)
