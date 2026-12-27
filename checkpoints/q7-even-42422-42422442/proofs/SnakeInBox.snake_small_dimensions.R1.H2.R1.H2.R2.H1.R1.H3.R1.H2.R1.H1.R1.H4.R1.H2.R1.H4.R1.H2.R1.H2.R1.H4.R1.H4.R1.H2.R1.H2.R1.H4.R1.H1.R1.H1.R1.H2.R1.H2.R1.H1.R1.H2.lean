import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s32909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 90673421238057828838834188) (lf 7896125292435443646508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663119) (lf 140754334679156) (lf 1663119) (lf 1663119)) (lf 13503584177088541540398)) (node (node (lf 1155085) (lf 9297978747454954586128) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 698140414741495816) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415315) (lf 7231862345302922264590) (lf 135804250415315) (lf 135804250415315)) (lf 69826975260759)) (node (node (lf 12013723795) (lf 112161863598126) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 1130493676355878932) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 140749837041720) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 15033958544) (lf 138553498501216) (lf 15033958544) (lf 15033958544)) (node (lf 125907840344261) (lf 1071957876786708536) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3326265))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 139649654702126) (lf 7449468943) (lf 7449468943)) (node (lf 12396716465226405969936) (lf 738665111048454152) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7584211053)) (node (node (lf 112711552835717) (lf 9298239956233342550032) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 1130534357481406472) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 9076861011850404134926) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1024123)) (node (node (lf 954862087049461892) (lf 1474612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 140754333892628) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1098997064119550032) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 1130537660042870852) (lf 48933703852101) (lf 48933703852101)) (lf 131957033337000) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834159) (lf 123157516910646) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610181) (lf 1098953083654373384) (lf 64327403610181) (lf 64327403610181)) (lf 140753663525096)) (node (node (lf 96216999387275) (lf 138549069316126) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639155) (lf 85221547048972) (lf 12416639155) (lf 12416639155)) (node (lf 1827037) (lf 1153049058022850582) (lf 1827037) (lf 1827037)) (lf 9445872513900345131228)) (node (node (lf 100066162565266) (lf 117660629778496) (lf 100066162565266) (lf 100066162565266)) (node (lf 8523358271) (lf 140754333909014) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1153051262549065832) (lf 942183) (lf 942183)) (lf 3162391)) (node (node (lf 31338833158153) (lf 9371756729744811786280) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 138005219033168) (lf 128107668906181) (lf 128107668906181)) (lf 68726792429613) (lf 3342681))) (node (node (node (lf 110512261111941) (lf 7527028265980833103888) (lf 110512261111941) (lf 110512261111941)) (node (lf 11216124835160998084624) (lf 9298239989218691383372) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 121510330671253) (lf 7969732107153134878732) (lf 121510330671253) (lf 121510330671253)) (lf 13724904574675183108148)) (node (node (lf 1140957193) (lf 98967589650476) (lf 1140957193) (lf 1140957193)) (node (lf 11511056563710617616424) (lf 738675560569667598) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321749) (lf 1044925280483409956) (lf 6510321749) (lf 6510321749)) (lf 141304359002353)) (node (node (lf 1288081174635470862) (lf 131955086458956) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 1098968479434702884) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3260709)) (node (node (lf 1044936279962452104) (lf 7084333445201925619756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 1099005862830047336) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590605) (lf 3342691)))) (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 8855446056262632734764) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528078) (lf 630578719991365640) (lf 130856783528078) (lf 130856783528078)) (lf 132507192090799)) (node (node (lf 5167521805) (lf 109960827043856) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 1130504670667014152) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 9076536752677232869390) (lf 16577667287) (lf 16577667287)) (lf 13798732086116386390070)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 1130511268542185492) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 9076861034940148318264) (lf 8523604055) (lf 8523604055)) (lf 3227907)) (node (node (lf 10773348923201055662084) (lf 139654083887216) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 125908377247941) (lf 140754334187576) (lf 125908377247941) (lf 125908377247941)) (lf 108807456308923179341512744) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 12819226767) (lf 8855337974269622157364) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 828737103596027912) (lf 1728595) (lf 1728595)) (lf 62129722695761)) (node (node (lf 918828891648401546) (lf 92369580261406) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 1130538755527983112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346960968) (lf 140747421122580) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 2056435)) (node (node (lf 30238650327059) (lf 109963377180726) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 882790749182656534) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 140753058463824) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326217)) (node (node (lf 1026919682362613892) (lf 7527046293573482151976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166948361) (lf 140754334285892) (lf 48933166948361) (lf 48933166948361)) (lf 15906726091) (lf 3457357))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 7583670313) (lf 112163608428616) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530437) (lf 1153040260990173192) (lf 119311307530437) (lf 119311307530437)) (lf 16577896691)) (node (node (lf 11745239183) (lf 98967321215016) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 1044920335097200652) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 1153056754604359702) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 963870386419851410) (lf 138551351017536) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 1130511269615927332) (lf 8523341871) (lf 8523341871)) (lf 1990885) (lf 3375389)) (node (node (lf 7046766601) (lf 109962437656616) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 1130531064315183192) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 109962438189188) (lf 7084324422609508073488) (lf 109962438189188) (lf 109962438189188)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (node (lf 8117540287063797563540) (lf 7969822179145682452492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706483601589)) (node (node (lf 79724190736521) (lf 112161729380396) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719541) (lf 1130511268139532302) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 1107975676206120996) (lf 8389369941) (lf 8389369941)) (lf 141304358904001)) (node (node (lf 12819095695) (lf 117661971955796) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 140748495478820) (lf 12953559225) (lf 12953559225)) (lf 15638241477) (lf 3178801)) (node (node (lf 11611234443) (lf 8264952087519248678956) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 140754334580840) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368016167116) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 139649520484396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395921) (lf 6789041405042750504968) (lf 53331750395921) (lf 53331750395921)) (lf 17114718443)) (node (node (lf 5167751181) (lf 112159850332176) (lf 5167751181) (lf 5167751181)) (node (lf 99517816152213) (lf 137997836746760) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716439) (lf 1153022669206519822) (lf 16577716439) (lf 16577716439)) (lf 140204310421687)) (node (node (lf 5704425477) (lf 100067638165556) (lf 5704425477) (lf 5704425477)) (node (lf 2056371) (lf 1044920335634071572) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 140750642348100) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 95119098552453) (lf 9297915704756752678942) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964864197) (lf 1130522266879852612) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132506789388489) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 3154485289) (lf 9298077846437966217268) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 1153022668803866632) (lf 16309199059) (lf 16309199059)) (lf 132507192107241)) (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 698139315498287116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 7231862349700968775702) (lf 123709622493385) (lf 123709622493385)) (lf 14020088513050138345532)) (node (node (lf 10256777031044682629126) (lf 123157516910646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 1044920335768289302) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 140753998102608) (lf 15101305049) (lf 15101305049)) (lf 3162383)) (node (node (lf 12215238824) (lf 94569274638376) (lf 12215238824) (lf 12215238824)) (node (lf 57729796874249) (lf 138004279394384) (lf 57729796874249) (lf 57729796874249)) (lf 9224444023324234301610) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362412049) (lf 9298239987019668127816) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319253) (lf 6051171644292049518604) (lf 134704470319253) (lf 134704470319253)) (lf 16577880243)) (node (node (lf 11745353871) (lf 112161460944936) (lf 11745353871) (lf 11745353871)) (node (lf 16577454263) (lf 1071941932861472780) (lf 16577454263) (lf 16577454263)) (node (lf 1826971) (lf 8707691955289546227748) (lf 1826971) (lf 1826971)) (lf 115457101795695841518534718)) (node (node (lf 156134677839884) (lf 117661166649416) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575583) (lf 972867689868099620) (lf 12953575583) (lf 12953575583)) (lf 7315726437) (lf 3490077)) (node (node (lf 15637749925) (lf 116559507521576) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1130534362850115672) (lf 13758980235) (lf 13758980235)) (lf 139104127639725) (lf 3473761))) (node (node (node (lf 2885804043) (lf 7895981161854204739600) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 139654083887216) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834291348) (lf 1062926485121794060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 134705544077493)) (node (node (lf 79724123619464) (lf 131952938975276) (lf 79724123619464) (lf 79724123619464)) (node (lf 105565532897460) (lf 1130522263255973902) (lf 105565532897460) (lf 105565532897460)) (node (lf 1024093) (lf 8781695104366632828964) (lf 1024093) (lf 1024093)) (lf 141304224555201)) (node (node (lf 15100797073) (lf 139652204838996) (lf 15100797073) (lf 15100797073)) (node (lf 1613893) (lf 101165472284728) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3195187)) (node (node (lf 1053937981860438154) (lf 9371756731943835041836) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140) (lf 3195245)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 8855337970971087274030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 1152999579059339272) (lf 62127843385361) (lf 62127843385361)) (lf 1144046262788374702)) (node (node (lf 112711552835723) (lf 117657408552976) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 1130531058946473992) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1062927584633421838) (lf 1777753) (lf 1777753)) (lf 139654554599606)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 1130534358286712852) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1153049061109858372) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 125905424130181) (lf 109961766567966) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964839556) (lf 1130533261996294212) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957033566408) (lf 3178821))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 4362461225) (lf 9372080995515052818484) (lf 4362461225) (lf 4362461225)) (node (lf 16309182611) (lf 1153029265873731592) (lf 16309182611) (lf 16309182611)) (lf 1153054011731837160)) (node (node (lf 9961448974183116652550) (lf 116558836432926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65425170178103) (lf 828747552983023628) (lf 65425170178103) (lf 65425170178103)) (node (lf 123159866671304) (lf 1153029266813255702) (lf 123159866671304) (lf 123159866671304)) (lf 141304224719037)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1135012671898681516) (lf 1071941933532561430) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 1153055659521900632) (lf 843877) (lf 843877)) (lf 3293455)) (node (node (lf 1384489) (lf 7379508369780556333096) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 138004682096720) (lf 13490495625) (lf 13490495625)) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 9740205152083120300038) (lf 6346436645261274316816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11215908652483279650832) (lf 8855392030659290234956) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704738771141) (lf 6051207673089068548108) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415221)) (node (node (lf 1140973581) (lf 1376296) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558581) (lf 1107970729880502284) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 7969876235535350530084) (lf 2056395) (lf 2056395)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1062939682415673380) (lf 17114325175) (lf 17114325175)) (lf 7852630117) (lf 3490079)) (node (node (lf 101716168319113) (lf 9298167911833444024360) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 1062977065811017832) (lf 44535388921925) (lf 44535388921925)) (lf 132507057823917) (lf 3162467))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 1130480481410842632) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 1153052355886694412) (lf 65426781003799) (lf 65426781003799)) (lf 1103514964915290292)) (node (node (lf 5570207763) (lf 98967723868206) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751533025017898) (lf 1130533258372415502) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14832804045) (lf 882806687403638840) (lf 14832804045) (lf 14832804045)) (lf 1157564759124213952)) (node (node (lf 15033680016) (lf 138552827412566) (lf 15033680016) (lf 15033680016)) (node (lf 11953940561512800755716) (lf 1044936279022436408) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9003074085041038983332) (lf 3178809)) (node (node (lf 3020201997) (lf 7527172396562072010796) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 140754334613612) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826438324271) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958111) (lf 140753998405750) (lf 1958111) (lf 1958111)) (lf 13503584176538450182190)) (node (node (lf 3020005387) (lf 105562780467216) (lf 3020005387) (lf 3020005387)) (node (lf 31339638464533) (lf 738675560167014408) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 738668409583337486) (lf 119311441748119) (lf 119311441748119)) (lf 69826975162455)) (node (node (lf 14161207443) (lf 116559910174766) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 828747553519894548) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 8560262128882793775160) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1130534360702631992) (lf 112713432342661) (lf 112713432342661)) (lf 62129453998121) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 7379517383576880857140) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716473473078755344) (lf 8560027915313891016712) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856913489)) (node (node (lf 774698310208405636) (lf 138548129792016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460757) (lf 1098963530357309448) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549291054346977364) (lf 738671708118220820) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1040507)) (node (node (lf 954862087049461892) (lf 138550545711156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499765) (lf 738675561106538518) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 140751984590928) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913)) (node (node (lf 810742502202318980) (lf 6641602578033813061672) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874309) (lf 1107993270875504708) (lf 57729796874309) (lf 57729796874309)) (lf 7449976939) (lf 3342661))) (node (node (node (lf 1006706695) (lf 109960827043856) (lf 1006706695) (lf 1006706695)) (node (lf 7583686673) (lf 131953610063926) (lf 7583686673) (lf 7583686673)) (node (lf 48933972254741) (lf 140746615816200) (lf 48933972254741) (lf 48933972254741)) (lf 1990771)) (node (node (lf 9731956875) (lf 139648580960286) (lf 9731956875) (lf 9731956875)) (node (lf 12819308727) (lf 137998105182220) (lf 12819308727) (lf 12819308727)) (node (lf 1810643) (lf 9076861016248450646038) (lf 1810643) (lf 1810643)) (lf 9445872513900345131196)) (node (node (lf 117658348609682) (lf 123158187999296) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228309023) (lf 828752501791981604) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 9076870070726705397868) (lf 942187) (lf 942187)) (lf 3211543)) (node (node (lf 57728185999397) (lf 7527172394363048755240) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 17181139024) (lf 119310502109321) (lf 119310502109321)) (lf 68726792233005) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 8855193839290336739344) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 8560027917512914272268) (lf 134705007206549) (lf 134705007206549)) (lf 13724936101521842143284)) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 1405154423445291048) (lf 1130493675953225742) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510321741) (lf 1062939679261327396) (lf 6510321741) (lf 6510321741)) (lf 141304359002337)) (node (node (lf 10671546511) (lf 1671244) (lf 10671546511) (lf 10671546511)) (node (lf 4362592313) (lf 1130537657895387172) (lf 4362592313) (lf 4362592313)) (lf 6778560549) (lf 3309861)) (node (node (lf 1400875) (lf 7527055302971760164908) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1130537662458789992) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590573) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 9298167914032467279916) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 7969624018563054534664) (lf 53331750395977) (lf 53331750395977)) (lf 17114734831)) (node (node (lf 42334217707533) (lf 7822338300747308433424) (lf 42334217707533) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 882790748243132424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384919) (lf 7231952417295469838350) (lf 14564384919) (lf 14564384919)) (lf 13798732086116386258998)) (node (node (lf 3556941843) (lf 1425454) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 85222083919892) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 972885277557784644) (lf 6376054815) (lf 6376054815)) (lf 3260675)) (node (node (lf 10773348927599102173188) (lf 2064508) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 117111747289221) (lf 107762542051396) (lf 117111747289221) (lf 117111747289221)) (lf 13282128667113555558440) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7969822176946659196936) (lf 5839167571) (lf 5839167571)) (lf 7584194665)) (node (node (lf 918828891447050372) (lf 94568603549726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 140747891343368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509781) (lf 1153040261795479572) (lf 123709622509781) (lf 123709622509781)) (lf 2056427)) (node (node (lf 47830836371475) (lf 112162400469046) (lf 47830836371475) (lf 47830836371475)) (node (lf 1024061) (lf 1130511268676403222) (lf 1024061) (lf 1024061)) (node (lf 15101321433) (lf 1071986461069115472) (lf 15101321433) (lf 15101321433)) (lf 3178765)) (node (node (lf 1026919682631049348) (lf 7822194198753371848744) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 118757658394704) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 3178833))) (node (node (node (lf 22541129293831) (lf 123154966773776) (lf 22541129293831) (lf 22541129293831)) (node (lf 4362444817) (lf 8855392028460266979400) (lf 4362444817) (lf 4362444817)) (node (lf 119311307530389) (lf 8707908112678497615880) (lf 119311307530389) (lf 119311307530389)) (lf 16443662547)) (node (node (lf 96217938911371) (lf 100066832859176) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388631) (lf 1130531059214909452) (lf 12282388631) (lf 12282388631)) (node (lf 1827027) (lf 7231952429390097743908) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 1302683) (lf 139650862661696) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 90170356006948) (lf 8523341855) (lf 8523341855)) (lf 1990891) (lf 3391773)) (node (node (lf 57728185999369) (lf 7822338313941447966760) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246156249423882) (lf 1062968269717995608) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 132507057873101) (lf 3375457))) (node (node (node (lf 109962438246537) (lf 7379472327789397770256) (lf 109962438246537) (lf 109962438246537)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1153022669072302092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 9731956877) (lf 116559775957036) (lf 9731956877) (lf 9731956877)) (node (lf 101717107974313) (lf 85221681266702) (lf 101717107974313) (lf 101717107974313)) (node (lf 761941) (lf 140748494864420) (lf 761941) (lf 761941)) (lf 141304358772929)) (node (node (lf 14966579343) (lf 131955623329876) (lf 14966579343) (lf 14966579343)) (node (lf 17248559293) (lf 140754334023716) (lf 17248559293) (lf 17248559293)) (lf 15638241445) (lf 3211569)) (node (node (lf 15772000427) (lf 8855247897879028072492) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1071986464089030764) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368016167084) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 8855247898978539700270) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843418129) (lf 639585919246123016) (lf 62127843418129) (lf 62127843418129)) (lf 140203773485231)) (node (node (lf 81000834017446539126980612) (lf 116557896908816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573477) (lf 972862740790706184) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038103) (lf 9076680867865308987406) (lf 14967038103) (lf 14967038103)) (lf 135805995245751)) (node (node (lf 5704687637) (lf 105565196386356) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 1130531059751780372) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 8560262135479863541828) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 125905692598437) (lf 8855211861385427648542) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284611965060) (lf 1044942876092203076) (lf 954875284611965060) (lf 954875284611965060)) (lf 132506789388457) (lf 3506497))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 4362461229) (lf 116560312827956) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 882780299124572168) (lf 14295916691) (lf 14295916691)) (lf 141303419363565)) (node (node (lf 25840603750411) (lf 105563719991326) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 698140415009931276) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 738672807629848598) (lf 123159866687700) (lf 123159866687700)) (lf 114852565098911132447113276)) (node (node (lf 10256777044239291965458) (lf 131953610063926) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685058221) (lf 1130531059885998102) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 8707908156658962727000) (lf 17248821469) (lf 17248821469)) (lf 3211535)) (node (node (lf 1425576) (lf 7084333443002902364200) (lf 1425576) (lf 1425576)) (node (lf 57730333745161) (lf 129752774836304) (lf 57730333745161) (lf 57730333745161)) (lf 1941613) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 139647641436176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7583834153) (lf 9372026963314640552008) (lf 7583834153) (lf 7583834153)) (node (lf 121510599237829) (lf 639588118269378572) (lf 121510599237829) (lf 121510599237829)) (lf 16309182643)) (node (node (lf 783713206245908618) (lf 117659019165736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577388695) (lf 1130534357749841932) (lf 16577388695) (lf 16577388695)) (node (lf 1728715) (lf 8781478931584518651940) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 156136825323532) (lf 131954818023496) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114341567) (lf 1130522264732368932) (lf 17114341567) (lf 17114341567)) (lf 7852597349) (lf 3522845)) (node (node (lf 12416524425) (lf 9298113868637915480104) (lf 12416524425) (lf 12416524425)) (node (lf 1925323) (lf 1130537661385048152) (lf 1925323) (lf 1925323)) (lf 130307900154029) (lf 3490145))) (node (node (node (lf 5033287691) (lf 8855211853688846254096) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 9372081028500401651824) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 140746884251660) (lf 1761367) (lf 1761367)) (lf 1135041812513980628)) (node (node (lf 1204243) (lf 1409068) (lf 1204243) (lf 1204243)) (node (lf 101717040857256) (lf 1044920335231418382) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101305045) (lf 1153049058962374692) (lf 15101305045) (lf 15101305045)) (lf 141303419248833)) (node (node (lf 15101075615) (lf 123159664394326) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 138001057972280) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3277107)) (node (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1108015261108060268) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298240007367613317292) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 8855355985369596788782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192721) (lf 666607517010395144) (lf 62128917192721) (lf 62128917192721)) (lf 1974385)) (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 1062934733338279944) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1098956382189256718) (lf 53332287348821) (lf 53332287348821)) (lf 135805928128694)) (node (node (lf 98966046916740) (lf 117659824472116) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575925) (lf 1130537656821645332) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 9076861041537218084932) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1761481) (lf 1071964473856475204) (lf 1761481) (lf 1761481)) (lf 131957033566376) (lf 3195205))) (node (node (node (lf 11074183301) (lf 95667175669776) (lf 11074183301) (lf 11074183301)) (node (lf 3154452497) (lf 105565330604086) (lf 3154452497) (lf 3154452497)) (node (lf 1089988771796639890) (lf 972852292208951304) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507124990184)) (node (node (lf 9961448981879765196810) (lf 117658348077086) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508503) (lf 1130504670935449612) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 972859988790345750) (lf 778333) (lf 778333)) (lf 141304224653533)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 1130537656955863062) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 1153056759033544792) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 3825541157) (lf 7822230227550390878248) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 134150821412944) (lf 15638143177) (lf 15638143177)) (lf 68727060930605) (lf 3211609))) (node (node (node (lf 9740205152083120300036) (lf 6641584550441164013584) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11216124825265393434640) (lf 9298113888429124780108) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311307415701) (lf 6789140486433576091660) (lf 119311307415701) (lf 119311307415701)) (lf 68727329169461)) (node (node (lf 1140973577) (lf 138549740404776) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558569) (lf 140747891376140) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 8560172045895129923620) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)) (node (node (lf 1288063580368977934) (lf 116561923440716) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 1130533259848810532) (lf 12819226783) (lf 12819226783)) (lf 7315693637) (lf 3178789)) (node (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 1130533264412213352) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091597) (lf 3195235))) (node (node (node (lf 11476787339) (lf 9297942718657935556624) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 698136016694919176) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856315822162) (lf 6051198666989325418510) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9298262528114529304756)) (node (node (lf 10134659219) (lf 100067235512366) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 1130537656418992142) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 7969876246530466807864) (lf 16980353237) (lf 16980353237)) (lf 9482770506746634698944)) (node (node (lf 15033958558) (lf 139652339056726) (lf 15033958558) (lf 15033958558)) (node (lf 11953940565910847266820) (lf 1130531062167699512) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449944167) (lf 3211577)) (node (node (lf 7315234853) (lf 7822320301741961707564) (lf 7315234853) (lf 7315234853)) (node (lf 8707854107422429315212) (lf 1130537662861443182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291503) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 112161729380396) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826959) (lf 140754334695542) (lf 1826959) (lf 1826959)) (lf 140203907735787)) (node (node (lf 5167489035) (lf 7527172381168909221904) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864357) (lf 1130493675550572552) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967054551) (lf 7969732108252646506510) (lf 14967054551) (lf 14967054551)) (lf 69826975031351)) (node (node (lf 14161436819) (lf 117659421818926) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 1130504671472320532) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 8707836081472738623544) (lf 8523620447) (lf 8523620447)) (lf 3195139)) (node (node (lf 10773132750418941878276) (lf 1966192) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125908377215173) (lf 1130537659237564472) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040712) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 7822239241346715402292) (lf 11745452175) (lf 11745452175)) (node (lf 12396716473473078722576) (lf 8707601867903835865096) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7584211049)) (node (node (lf 918813498284261508) (lf 139647641436176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 1130537656016338952) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549287205854937160) (lf 828743700665794580) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2072827)) (node (node (lf 116560313360516) (lf 139650057355316) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389107765) (lf 1130493676490096662) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1062977062656868432) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681)) (node (node (lf 1026919682631073957) (lf 7084324435803647606824) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120437257) (lf 1130538759554515012) (lf 44535120437257) (lf 44535120437257)) (lf 7449960523) (lf 3293515))) (node (node (node (lf 1543577607) (lf 112159850332176) (lf 1543577607) (lf 1543577607)) (node (lf 4362444841) (lf 8855337980866691924032) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610133) (lf 8560262102494514708488) (lf 64327403610133) (lf 64327403610133)) (lf 7986913395)) (node (node (lf 96217938927759) (lf 94569274638376) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639127) (lf 972862741059141644) (lf 12416639127) (lf 12416639127)) (node (lf 1810635) (lf 1153052356557783062) (lf 1810635) (lf 1810635)) (lf 9445872513900345000124)) (node (node (lf 117659959222418) (lf 131954281152576) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341879) (lf 1130504672546062372) (lf 8523341879) (lf 8523341879)) (node (lf 1594336947366314084) (lf 9076897092324469669996) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277079)) (node (node (lf 3825541129) (lf 7822320299542938452008) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906121) (lf 17181925456) (lf 128107668906121) (lf 128107668906121)) (lf 110016824881924623630630988) (lf 3391835))) (node (node (node (lf 92368641532036) (lf 6641602564839673528336) (lf 92368641532036) (lf 92368641532036)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 8781388846397831544844) (lf 134704470204565) (lf 134704470204565)) (lf 139104664576213)) (node (node (lf 5435957257) (lf 105564659515436) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271937331240) (lf 1130504671069667342) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8389402717) (lf 1071946878650286116) (lf 8389402717) (lf 8389402717)) (lf 141304359002305)) (node (node (lf 12819095703) (lf 138552156323916) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 1107975678689460260) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 3326245)) (node (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1108013062084804712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307497500845) (lf 3211625)))) (node (node (node (node (lf 1161938600137375748) (lf 3162487) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1152998479547695112) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735727)) (node (node (lf 3020005381) (lf 7896125277042280857616) (lf 3020005381) (lf 3020005381)) (node (lf 101716973740197) (lf 1130511267736879112) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650899) (lf 828740402130911246) (lf 16577650899) (lf 16577650899)) (lf 13798700558169410289718)) (node (node (lf 5704425491) (lf 138550143057966) (lf 5704425491) (lf 5704425491)) (node (lf 1466539) (lf 137998642053140) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 1044942872669454404) (lf 8523603999) (lf 8523603999)) (lf 3285391)) (node (node (lf 10773348927599370608644) (lf 2080894) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311429) (lf 138001863278660) (lf 125907840311429) (lf 125907840311429)) (lf 13282160193960348811304) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 16040452239) (lf 8855355988668131672116) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469814947858) (lf 8560117987306438590472) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 7584194641)) (node (node (lf 918828891648401540) (lf 95668115193886) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 140754333794312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764553) (lf 9076861015148939018260) (lf 119311441764553) (lf 119311441764553)) (lf 2072701)) (node (node (lf 47830836371463) (lf 116560447045686) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559221) (lf 85222218137622) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1108015258624950352) (lf 17248821471) (lf 17248821471)) (lf 3195149)) (node (node (lf 12282355881) (lf 8264916056523206393896) (lf 12282355881) (lf 12282355881)) (node (lf 57730333810761) (lf 138003205521488) (lf 57730333810761) (lf 57730333810761)) (lf 16040943819) (lf 3211601))) (node (node (node (lf 40133315338247) (lf 131951059927056) (lf 40133315338247) (lf 40133315338247)) (node (lf 7583834157) (lf 116561655005256) (lf 7583834157) (lf 7583834157)) (node (lf 134704470319301) (lf 1153049057083326472) (lf 134704470319301) (lf 134704470319301)) (lf 16443662515)) (node (node (lf 10671480971) (lf 105564391079976) (lf 10671480971) (lf 10671480971)) (node (lf 16577388723) (lf 1062934733606715404) (lf 16577388723) (lf 16577388723)) (node (lf 1827019) (lf 828752496758816804) (lf 1827019) (lf 1827019)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 90168208523300) (lf 12953575607) (lf 12953575607)) (lf 16242262244) (lf 3440925)) (node (node (lf 12416524453) (lf 8855355982071061905448) (lf 12416524453) (lf 12416524453)) (node (lf 1679563) (lf 1130533263338471512) (lf 1679563) (lf 1679563)) (lf 132507057873069) (lf 3408225))) (node (node (node (lf 1138699) (lf 7527046280379342618640) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 9298240000213807661152) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 7969876222341210996748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461493)) (node (node (lf 9731956873) (lf 117659287601196) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719529) (lf 137998239399950) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 8560262117887677497380) (lf 8389369933) (lf 8389369933)) (lf 141304224686305)) (node (node (lf 8191210140077751713934) (lf 1736788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 882806692436803640) (lf 17248559289) (lf 17248559289)) (lf 16443613413) (lf 3244337)) (node (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 1130534364192292972) (lf 130306960629957) (lf 130306960629957)) (lf 8855504637150434525356) (lf 3342697)))) (node (node (node (node (lf 9799024772) (lf 3309943) (lf 9799024772) (lf 9799024772)) (node (lf 1062944631225090188) (lf 8855301942174068244526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 7969633025762309292040) (lf 62128917192777) (lf 62128917192777)) (lf 16040943791)) (node (node (lf 95117487743115) (lf 9371900831738748370960) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573461) (lf 1130522262853320712) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 972855590743834638) (lf 16577650839) (lf 16577650839)) (lf 140204310192311)) (node (node (lf 10182981059645083369476) (lf 109963242962996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056363) (lf 1062934734143586324) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 8707836088069808390212) (lf 1827031) (lf 1827031)) (lf 3416479)) (node (node (lf 99517145063557) (lf 95668115193886) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878649892996) (lf 1130531062973005892) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108474212521) (lf 3522881))) (node (node (node (lf 10000375941) (lf 86871082516496) (lf 10000375941) (lf 10000375941)) (node (lf 3154485265) (lf 9298239976024551850036) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 7969876220142187741192) (lf 16309215443) (lf 16309215443)) (lf 141303419363561)) (node (node (lf 25840603750407) (lf 109961766567966) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796951) (lf 738675560435449868) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374647496) (lf 7969732112650693017622) (lf 119311374647496) (lf 119311374647496)) (lf 141304224719085)) (node (node (lf 10256777044238822162438) (lf 1490998) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 1062934734277804054) (lf 16980091061) (lf 16980091061)) (node (lf 17248821465) (lf 1153049062452035672) (lf 17248821465) (lf 17248821465)) (lf 3244303)) (node (node (lf 1491112) (lf 8855220874082240544808) (lf 1491112) (lf 1491112)) (node (lf 14564270277) (lf 138004547862608) (lf 14564270277) (lf 14564270277)) (lf 68726792478797) (lf 3162451))) (node (node (node (lf 79791760605864921497911300) (lf 86871082516496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583637521) (lf 138551887888456) (lf 7583637521) (lf 7583637521)) (node (lf 134705007239381) (lf 1152999579327774732) (lf 134705007239381) (lf 134705007239381)) (lf 9224480056519836713138)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1098963530625744908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1153022670682914852) (lf 2056403) (lf 2056403)) (lf 141304358953151)) (node (node (lf 156136825651220) (lf 1638472) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292335) (lf 1044925283906158628) (lf 12819292335) (lf 12819292335)) (lf 7047258181) (lf 3359007)) (node (node (lf 15637881001) (lf 8855446054063609479208) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 140751985139800) (lf 1663115) (lf 1663115)) (lf 139104396091621) (lf 3514795))) (node (node (node (lf 9597722763) (lf 94567664025616) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177462849682) (lf 85221547401228) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254355) (lf 8707836057283482812428) (lf 65426915254355) (lf 65426915254355)) (lf 1135041812513980596)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897448) (lf 1130531059349127182) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305037) (lf 9076861023945032040484) (lf 15101305037) (lf 15101305037)) (lf 1157564759124345056)) (node (node (lf 15101075601) (lf 131955757547606) (lf 15101075601) (lf 15101075601)) (node (lf 11953940565911115726917) (lf 972878684984377400) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16443547813) (lf 3424565)) (node (node (lf 3020251173) (lf 9371765739143089799212) (lf 3020251173) (lf 3020251173)) (node (lf 990904631520952460) (lf 1108015258960576620) (lf 990904631520952460) (lf 990904631520952460)) (lf 1957999) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9371909855430677545006) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755400) (lf 1153003977105915912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856946281)) (node (node (lf 112709673787525) (lf 9298167898639304491024) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 1130533257969762312) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 140747018469390) (lf 53332287348809) (lf 53332287348809)) (lf 139654554370230)) (node (node (lf 116558232961156) (lf 123157382692916) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575917) (lf 1107970730417373204) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1044953867785797712) (lf 1826975) (lf 1826975)) (lf 3383707)) (node (node (lf 125906229502117) (lf 9371909846634584522782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1753288) (lf 1130534361507938372) (lf 1753288) (lf 1753288)) (lf 1080992018976014504) (lf 3227973))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (node (lf 7583686697) (lf 8855337975369133785142) (lf 7583686697) (lf 7583686697)) (node (lf 1744981) (lf 1044909887320621064) (lf 1744981) (lf 1744981)) (lf 140753663541484)) (node (node (lf 9961448981879765196806) (lf 131951999451166) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11437260579666835947542) (lf 882790748511567884) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 778315) (lf 140747555340310) (lf 778315) (lf 778315)) (lf 141304224653501)) (node (node (lf 118209782145171) (lf 112163071557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 1107970730551590934) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 8781713156148537688168) (lf 942181) (lf 942181)) (lf 3195157)) (node (node (lf 2751766537) (lf 98967321215016) (lf 2751766537) (lf 2751766537)) (node (lf 14564270217) (lf 138005084799056) (lf 14564270217) (lf 14564270217)) (lf 62129722466349) (lf 3277145))) (node (node (node (lf 92918464454789) (lf 7084306408210998558736) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124835161132335120) (lf 9371900864724097204300) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 134704738771093) (lf 7231862344203410636812) (lf 134704738771093) (lf 134704738771093)) (lf 13724936101522781798484)) (node (node (lf 44531361898505) (lf 139649252048936) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 140754333827084) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 8781532974780047196196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099197104318)) (node (node (lf 1288081172555022350) (lf 117661435084876) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325167) (lf 1071946881670430756) (lf 17114325167) (lf 17114325167)) (lf 7315693605) (lf 3195173)) (node (node (lf 128104447385737) (lf 9372080988917983051816) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 1071984265065775208) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091565) (lf 3228003))) (node (node (node (lf 13624270987) (lf 98965710602256) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 1130481580922486792) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996333166656897046) (lf 666610815545278478) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1135041811574325428)) (node (node (lf 12013707411) (lf 105564793733166) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 1107970730014720014) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1153029269094957112) (lf 16980353229) (lf 16980353229)) (lf 1157564758318907584)) (node (node (lf 123158188507280) (lf 131956428636256) (lf 123158188507280) (lf 123158188507280)) (node (lf 11953940565911115702276) (lf 1062950677531951160) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7986815079) (lf 3277113)) (node (node (lf 7315234829) (lf 8855337969871575646252) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097415308) (lf 1108016360619688046) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13503521126143666995246) (lf 3260783))))) (node (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 9371900847131911159852) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958031) (lf 5239505895649074839560) (lf 1958031) (lf 1958031)) (lf 16175194347)) (node (node (lf 3020038157) (lf 8855337954478412857360) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 828747552714588168) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 8560027918612425900046) (lf 122610110881943) (lf 122610110881943)) (lf 13798732086116386390102)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 882790749048438804) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 1153040264211398712) (lf 6510338079) (lf 6510338079)) (lf 3219847)) (node (node (lf 10773348927599370633253) (lf 138554572243056) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 117111478853765) (lf 140749837656120) (lf 117111478853765) (lf 117111478853765)) (lf 13282160193960349040680) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461164236816) (lf 1153011673687425032) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584211025)) (node (node (lf 7527046280383705464964) (lf 9372080975723843518480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 1107970729612066824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346977352) (lf 972858889278717972) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 2089211)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 1130504671606538262) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 1071984262045827152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293449)) (node (node (lf 1026915284316102788) (lf 7379472340983537303592) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57730333745221) (lf 140750642962500) (lf 57730333745221) (lf 57730333745221)) (lf 16040960235) (lf 3391821))) (node (node (node (lf 1543626759) (lf 116557896908816) (lf 1543626759) (lf 1543626759)) (node (lf 3020234769) (lf 8855355999663247949896) (lf 3020234769) (lf 3020234769)) (node (lf 64327135043605) (lf 8707836055084459556872) (lf 64327135043605) (lf 64327135043605)) (lf 7852679251)) (node (node (lf 10671497359) (lf 95668786282536) (lf 10671497359) (lf 10671497359)) (node (lf 16577405111) (lf 1130522263121756172) (lf 16577405111) (lf 16577405111)) (node (lf 2056413) (lf 1153055655092715542) (lf 2056413) (lf 2056413)) (lf 9445872513899808129212)) (node (node (lf 117659959279767) (lf 1572928) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228243487) (lf 882795697320525860) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1153056760375722092) (lf 1925349) (lf 1925349)) (lf 3326231)) (node (node (lf 7046897705) (lf 8855337967672552390696) (lf 7046897705) (lf 7046897705)) (node (lf 1044953874296242312) (lf 1044953871208480856) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 110016382146554406048989228) (lf 3440987))) (node (node (node (lf 109960827576452) (lf 6715389541134645952528) (lf 109960827576452) (lf 109960827576452)) (node (lf 11289920813158069854226) (lf 9372081013107238862932) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002018649834406084) (lf 9076536751577721241612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664576181)) (node (node (lf 10035389073414974177288) (lf 109962706092076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1405158271937314856) (lf 882790748645785614) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 794717) (lf 1098968476817162276) (lf 794717) (lf 794717)) (lf 141304358904033)) (node (node (lf 14966579351) (lf 139651667968076) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 1130538757407031332) (lf 17248559295) (lf 17248559295)) (lf 16443580645) (lf 3391789)) (node (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 140753058881640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104127393965) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3211639) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 138550008840236) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 5460875831733246869512) (lf 62128917192781) (lf 62128917192781)) (lf 16175194287)) (node (node (lf 5167489029) (lf 8855355968876922372112) (lf 5167489029) (lf 5167489029)) (node (lf 101716973740181) (lf 85221278613512) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 7969822180245194080270) (lf 14430134423) (lf 14430134423)) (lf 140204310421719)) (node (node (lf 3556941829) (lf 139649654702126) (lf 3556941829) (lf 3556941829)) (node (lf 1466523) (lf 972862741596012564) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1107993268392165444) (lf 15101321431) (lf 15101321431)) (lf 3318163)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 972885282054144068) (lf 125908377182341) (lf 125908377182341)) (lf 13282160193960214593576) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 112162266251316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 8707691939896383438856) (lf 14430150867) (lf 14430150867)) (lf 7584161873)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 698136016963354636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1153055654958497812) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675216444)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 137998776270870) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 140753326932048) (lf 141302345474265) (lf 141302345474265)) (lf 3244301)) (node (node (lf 12215238824) (lf 8855211866882985787432) (lf 12215238824) (lf 12215238824)) (node (lf 48933703852041) (lf 127553751547984) (lf 48933703852041) (lf 48933703852041)) (lf 16040943787) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 1179664) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583670289) (lf 131954818023496) (lf 7583670289) (lf 7583670289)) (node (lf 117112149942421) (lf 9076861008551869251592) (lf 117112149942421) (lf 117112149942421)) (lf 16577880275)) (node (node (lf 11745222795) (lf 109962437656616) (lf 11745222795) (lf 11745222795)) (node (lf 12819292311) (lf 1130533258238197772) (lf 12819292311) (lf 12819292311)) (node (lf 2056415) (lf 8560118002699601379364) (lf 2056415) (lf 2056415)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 137999715794980) (lf 12953575599) (lf 12953575599)) (lf 1876069) (lf 3473693)) (node (node (lf 11342749833) (lf 112161460944936) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 1071975468972752984) (lf 15772262603) (lf 15772262603)) (lf 139104127639757) (lf 3440993))) (node (node (node (lf 1006739467) (lf 7822194185559232315408) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 972854491232206860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664330421)) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 106115288703145) (lf 972862741193359374) (lf 106115288703145) (lf 106115288703145)) (node (lf 761933) (lf 8707908128071660404772) (lf 761933) (lf 761933)) (lf 141304224686273)) (node (node (lf 12953313425) (lf 138552693194836) (lf 12953313425) (lf 12953313425)) (node (lf 1153027620231151800) (lf 1130511270958104632) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676933) (lf 3309873)) (node (node (lf 15772016811) (lf 9297969755648862617644) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 1099008061853302892) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368015970476) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 7822320302841473335342) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 8559928836122088685576) (lf 53331750363153) (lf 53331750363153)) (lf 17114718383)) (node (node (lf 112709673787531) (lf 8855401004873196158992) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447589) (lf 1044920334828765192) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 1044913185855504398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139654554599638)) (node (node (lf 117110136283283) (lf 112162266251316) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150015983770) (lf 1071941933398343700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 1153040265016705092) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276696404100) (lf 1062957274601717828) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132506789159081) (lf 3547567))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (node (lf 7583686701) (lf 139650057355316) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (lf 141303419347177)) (node (node (lf 9961376916589078724614) (lf 112160789856286) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424767508531) (lf 1130493675819008012) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159866687688) (lf 8560172038198548529174) (lf 123159866687688) (lf 123159866687688)) (lf 141304224719069)) (node (node (lf 10256777044239291965446) (lf 138550679928886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 1130533258909286422) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 9076861052532334362712) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260687)) (node (node (lf 1491118) (lf 7084360464600666636328) (lf 1491118) (lf 1491118)) (node (lf 15638012101) (lf 130852286480464) (lf 15638012101) (lf 15638012101)) (lf 68726792478765) (lf 3359063))) (node (node (node (lf 9740205152082650513412) (lf 9297870661063897497616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583834129) (lf 139651399532616) (lf 7583834129) (lf 7583834129)) (node (lf 121510599237781) (lf 6051198665889813790732) (lf 121510599237781) (lf 121510599237781)) (lf 2007157)) (node (node (lf 9346855575561) (lf 131952670539816) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 1130537656284774412) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 882795692287361060) (lf 1728667) (lf 1728667)) (lf 9445881521099734106334)) (node (node (lf 156136825651212) (lf 138551887888456) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292319) (lf 1130531060825522212) (lf 12819292319) (lf 12819292319)) (lf 7047258149) (lf 3408159)) (node (node (lf 15637749897) (lf 123156577386536) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 140754334449752) (lf 1679437) (lf 1679437)) (lf 132507057823949) (lf 3539297))) (node (node (node (lf 11476770955) (lf 7084333429808762830864) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 698134917183275016) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 9076861010750892507148) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513849524)) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (node (lf 105565532881064) (lf 1062934733740933134) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980386013) (lf 9076870031144286797860) (lf 16980386013) (lf 16980386013)) (lf 1157564759124345024)) (node (node (lf 12886196368) (lf 1753174) (lf 12886196368) (lf 12886196368)) (node (lf 11953868503918762827780) (lf 1130522266074546232) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15369543845) (lf 3424567)) (node (node (lf 4094009381) (lf 8855301941074556616748) (lf 4094009381) (lf 4094009381)) (node (lf 1062962225558880396) (lf 1130538762238869612) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826572574767) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 8855446057362144362542) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632368042000) (lf 6789140484234552836104) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 62129856946257)) (node (node (lf 112711552868493) (lf 131951059927056) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 1071941932593037320) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 1153040261392826382) (lf 53332287332425) (lf 53332287332425)) (lf 1144050111280234678)) (node (node (lf 116560313360530) (lf 131953475846196) (lf 116560313360530) (lf 116560313360530)) (node (lf 532541) (lf 140747891441684) (lf 532541) (lf 532541)) (node (lf 17114587295) (lf 1062968266563715152) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1098986071620747332) (lf 1646665) (lf 1646665)) (lf 128108407095464) (lf 3260741))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (node (lf 4362461201) (lf 109963377180726) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 1062924286098538504) (lf 64327135158293) (lf 64327135158293)) (lf 140753663541480)) (node (node (lf 9961448981879698046982) (lf 1294366) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11437512784544570728498) (lf 1130511268005314572) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12765696389844770111562) (lf 1153040261929697302) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 139104664527037)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 140747891458070) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 9076861061328427384936) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 7046766629) (lf 9297969753449839362088) (lf 7046766629) (lf 7046766629)) (node (lf 15638012041) (lf 135250333057104) (lf 15638012041) (lf 15638012041)) (lf 68726792429645) (lf 3293529))) (node (node (node (lf 110510650499205) (lf 7379454313390888255504) (lf 110510650499205) (lf 110510650499205)) (node (lf 11216124835161132302352) (lf 131955086458956) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134705007206597) (lf 738667310071709708) (lf 134705007206597) (lf 134705007206597)) (lf 13724936101522781667380)) (node (node (lf 5435957263) (lf 95669054717996) (lf 5435957263) (lf 5435957263)) (node (lf 11511056563710617616424) (lf 698140415144149006) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810525) (lf 972867685371740196) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 1288081174635470870) (lf 123158993305676) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325151) (lf 1130534359360454692) (lf 17114325151) (lf 17114325151)) (lf 7852564549) (lf 3227941)) (node (node (lf 128105521160329) (lf 6641611587432091074604) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 1130534363923857512) (lf 44535388872717) (lf 44535388872717)) (lf 132507057627309) (lf 3260771))) (node (node (node (lf 7453250302387237781643) (lf 9371756716550672252944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 698139315229851656) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384979) (lf 6789140487533087719438) (lf 14564384979) (lf 14564384979)) (lf 2023543)) (node (node (lf 14161191059) (lf 109962840309806) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 738675560972320788) (lf 1548459) (lf 1548459)) (node (lf 1135030266232471756) (lf 972878680488017976) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1157563658807279808)) (node (node (lf 123158188507280) (lf 1835104) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747322053) (lf 1130533261190987832) (lf 117111747322053) (lf 117111747322053)) (lf 7986864231) (lf 3309881)) (node (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958091) (lf 140753461534830) (lf 1958091) (lf 1958091)) (lf 13503584177088541573166) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p32909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x317c23b8035026a03cc0914ecd876e255272fc01f06f63ab421e8ce70ace397a765c4631d931adc3394ec787760e742458cb3008a0164762c7270e3e1f2440d877f0e820eec1ce848919d2122c6598ec505660aec0da81d519993b161dd8ec5199a07544e44ec587760e742458cb3008a11cc172813706c20564675853502f53afe01e8ebe9d8706dc10e825f04b2186c2de8599076e0de466b4ec18482261275fc3c1072d3af631a8cea8e3b1c740b04ebb806a389275cc535096d3ade26683f2890f15442c54483890e120c26e4eb58d6a3ace2f58eb18a9619ca757c25f04b218840f98ce319d61ad42f585ef0a960f5c339843d06ed3ab62af844106f53aae2208ce69c7b0ee471e4ea98c9215cc2a64ea788860dea752c45519d614bc751c4b9073612ca74bc0f301ea04746514e3f8ae6116471f4005901a3a7c6738005073e0ecc1d58cdf19ae11643ca4005901a1d042be8e970d1a14f42c587eb0f921c9c0228135000a015a750c01f00ad3a5e022857d08e611dc66f839d076a3a6c66b87eb003e3a5a74fc57d0c8a154c346847308ee337c1ce839f076a3a6c1de8cd70fca1fac610881d0f92011400f879b0e4e0de41bd805507ae111c06a80db01c2328c6418c5f1d3b00d472a4e9b873e0ed42c5855519ad3a6600e801918bd059e0b38e709d2f015c74ac7c90e4d3a4e01680e9014d3a462b3859e9d1f011c037800c9d1b12141ce4e8b8ce609b42f94e89806201a239ac8110e693a1e245839c9d0b00440a04e838ffe1d12158c1df078a01aa156c2b105fa0ab236bc51b0c161b5a6cec35d1b393a0616e89208cfb00dc0d1467781f6046a2f9c67d0a9219da2f7c5f30a8e17ba73fc577035539f622784dc9cf701d40514e798ae619d273bc13902020abc1784e7586ae0d6c0db4e73916622bc16c88b09ce303ec0a14e6f8a8e1862736c56f07e217ca735c43909b939a63c587ec9ccf008c0ff8188993332643158c969ccb01d406940a780ea029a731c0750029398635386a50df1397e32486789cbb0d3c6d24e5b89e613d41cc478985f21e5c3c4477790321dda72cc6d30d31395e177867c9cab01d40524e5388621952403c81d100d0a3e147811a9ca307a400a4e4f807a11aa726c76110131ffc4044e4b84d20c5a724c1d30365391e02a875d8eba391640e87209c871f9c3b6c8110ed9390640d871e96372e141418b1a9c7f0f0c71ec033072d38ee2a686a90c9e1372410c03d072d1c5641087150f9a148a71cc4c909b60fd271bc06703c138d6424883f025e20d2717c6a91c5d38ce2aa83a306f138c6397875e9c5f192c26e4e2d8506155c013818a9c5715541d3858a9c53079c03d80d29c4f19bc3624e2581f60472056c51f06be1b72054c0a9001e02b2711c4f906fe0fd2710c6a70a2e1a5436d4e1f8cd619942a64e1d8652170c35847938fa61f543c946c78d4e0d4c28986eb0db60cc427b86c71c27169c7094e1b8a261a9c3758e1986a61b7270bc523088a055270ac4fd0d8d384e35286c50d8e3846324856d0a99047e08f80110249383e01e83929c1b0034383c7070e09382e29286cf1c1320ac3e54dbd800236f2703c35d1bcd38162b483909c0715ac0e8859c9c030b140ea81b49bff18942bd858c9bfb155c0c44dfb85aa125c134842f024137e6244839c9bef113422f84dc9beb0b4c3b2470d80f6089406947038ef21df4381870d101a1fa46f9c68d0a7a162a6e1c0011b8537c613883169bdf13e41fc477b9b921dea6f6c28719cd37ae19a8337035537a607d81449bcf1a9c36f4de58ffe1df26f1c03f0029378621784dc9bbf10f42524ddd8ade0fb41c84ddb89f213726ecc1e70421375e40e873c9017206c3fc470f8e1e202a6eac48f09b9374e6e487e49ba315dc01f83949b9f1f243d04dcd82c605046e5c01301a5372640e875c8ecb192434d47138e261d926e3c14f00fd37162218dc1800215542bd8dc09b8715546e0c58b1b7f36041bd4dbd894a36141bd4d8d8ffe1ef23aacd8d0ea936ee27a8da09b73064400a4dab9b561d526dbc5f5045d1c763aa871d0f9614926dac5710bd936ce08081409b6303ec0a04daf8c2e36b6068822e9b5720b43e54da98c2e369e0688da583ce08ba6d1c4f908d136861e683f49b3f363c2924d9d8d4e146c30b86dc9b371e74397c8110e5d36663ff873e8fe720443f94d978c9219ca6cac6a50d8d364e40e879a8f6f20b43db4d919ada1f323b3c8230ecd363e6a887cc9b1b20b440f47178e2e1ee26c5c7a10f921d8a6c4c32f1ae9361e0008377094a36163cd881d0f75360e0f38d6a8db31a9c36c4d818f3620743f24d7f8b4e17aa228c45109b935f629488269af702042d98d749af304641c584709acb0c9c6b24d779056207a6bac1e7042d35ce35283370bce1b226adc6a11ab535c66ae83649adf1e3c6b6c8230e9535ae0c78333042135a61468d609acf042432b846a9acb13c42dd86b09ac709a46b0c1e706660c5a6afc4f102a935766a8878e9ab713c43574d598ace16623cac573072d1c6e38d87948fb31c0c3ec85449aaf0d741a786f69aab03ec00a4d53885e11aa6a8c8231041353e41687549a9b20c43acc7d50eb120ae416882a9a97020410b47518666084a38cc82b105a1e32294c7190ea1149e273831f02a912ee29484bb0a4d35262d8831309b9) (ReplayFast.packedGroup 6 0x12c72f8cdf0e7a32cc6ab8ce90e96153c29c853b01aa2d3c5a580570e521c9c3c587c90f82200c3bf80db190601d40b18e65080a101c200821d19ca3c0c2fe860319ae186c12b86210abe166c1728ceb19c6339c3428ddf1d69355e24a839d076e335c2af8df519cd1cf60258e5f19be1d2c29e8539008a015c3908729103a1e2c3cd873d102e355c674847705761a326abc0db19061d2c025854f01aa2d3c5a58d5719ae156c2af8ce319ce19242a68eaf1946110c07a8377022a0f5c13b80a90ba219d2757c0db1906035401a86890ba639ea72fc74b0a9e14f429c83bb0d7e3b341ce859f19d232cc23981b9008a0aec02b87290f16205c3464d5580723bb2164c2c905e91e861e684088e973c0474c404b80961cfe0708c5e8dbf168c2e342b9853e047a0bec0f50269012e0be81b9036a0acc0d9835500962d3c5a581c504a2036c6668c831c020b1c1608075044a32cc674831706d20ae466f8eff08ee1e6440d8741026a03cc07a8ed700290ae61dd893a82fb03545a78b4b1d5e33a47628045008603846598c8318be38047668075199a337c0b18e65045208b420084050dbe3c0c66b8e5f0f421e6c3cf87c9103a1ffc3bf87bb0e7e05f46518281806a35520bec0090002110c6de811509520a0429084e702fa055c1b0874b05ca208c15c86850eae056c4d04ec581c2317c7628f01969e2d2c00b801f0036335c6518569076e0e541cb844f87de0fac1ce844f1dbd3b167628f009d9b0eec7434ec581c2317c5a78b4b00ea10042028f0319ae015c3908ec5103a3b3466f4f038ad200e41db8395072e0fbc00a843309b93c0606d8c829dff01d466f8e5f19ae00e41db8015073a101477ec437092d3be62b28039076e3bb61f883949d5f1afc66f8eaf1df2038462f80db190603545a78b4b1aae335c72f879b103a1c847768cb31df7011402b4eed85a612547764d579aae3bd277cc0e118be007c00d8cd719460fc43444ef787de0fac26e4ee78ad23b9a776c163028d3b7e28a84dc9daf00d46514eaf99c61afc66f8eaf036a3bd41698cd71966007c02280570e422074766c79b1cbd3abe35f8cdf01aa2d3c5a580db01c2320c62f8d5719ae007c72f87a10f361f2440e88010e42015c0228cb305a612540db84070d3a087467286cb0b4618842ff4e5f803e038462f837906f60f5c22186891945355e2b483b702d51afe1dd8df88d1300d406a80db1caa320a248c035014905ae03a8039072a0e5c00a83ef07d610cc26e851502d6399428d81ad0d390a8e67082a3092206e42a7859b0b3e0edc66b855b1cbe338a248cecd1cbe153c7668edf19be12447698ccd00b21c9c3e4877f0e521e2c40b8ce9169e2d2c2cd8599076e335c2af8ce70d120acc0db86bf19d5193632683168d7f007c02c87290f161f04390881d0f361ad475a8d57087a0ddc25483d70a4217a437a85a70a36379a344c53d0a721a2417286cb06c233ac35a86f689233b3402c8e5f0e4e1f243b78721103a1e6c2a78ecd1dbe337c5a78b4b0b320edc66b801f0abe339c324854d0b4e16a42d58ce50d7e0b340db8ed70d320874246849106ba3abc36e84dd06c23b0c35a84f30dfd0b3616682d1062d1afe2a786bf0cea19cc199843d0bde0f5c1bb4edf87763b7a766cce30ab63b32764c6491d520f4c30384dd0c7a117c76442a399c23bb41514ef1876e1672776ceed0aca06e4767470f8e1e1e82777c81b10193bb67768eef19d206e477a8cd719be338c0da81c5056633347008cb308ee3bc2777c1b91dde06d277ac3b71de715a42cf4ef1808a007c02987210e3e207440d879b0e823ab41bc837b026a339c1f1843d088603cc62f8ca3006a0a7c0914eef858e07146664eed99c606e41dd839d0b423a442448ce719d219140d9861b043a183c6728ee18b4615fc3fdc5fd0ff61f6e40e87db0a890a8e6708ee105453ba61cd88ce904310f44104ee19dc23334769c5651da53b867708cdf00b21c8440e879b0aca2d3c5a58ee9056606dc0da89551cbe0edc66b801f1d5a0dec775cce7087a3b766758eb59dba3ad435a820f040e3a2c6ab831680b30164000805a9dd31c84393881d0f921e6c3bf82e304ee397c2b28599076e335c00f8ead06f6339c21e8ceb0d6a17ca773c3b70b313b9616381b49dc7007c1bd4ee18776159476fce5f0b313b7675a86b503ce35ac2f94ed383aa3b3e72f859a9d8f3ac42f44ec38c921ad43394e5f8c6e33aa151cce1054633340ea88d885470a8c67148218882111466b882119450a8e1518cb31d8e337c4aa83b719ae007c02d8721103a1e6c1bd8379087a110c1f18ca31d76317a2cacd6d0ead0a8e76981b5036e3b1c66f8b4f1696011402c87210e521c9c40e878b0f921e6c3e0876f19d63b3c15d8ce91dae11cc25284a70a4225541db85970b2a335c00f8e5f1d5a110c7618ce719460d8432482a3052a1bf42a686d51db707bc18b4ed7873a1a6c1db864919ae3b446734ed39d8e337c1598ed319663b5c766cecd19ad3b662868e0a9daf007c76b805b1c8b39143cd4ed7803e0dec1bc844300b610f41f18ca30e4e317c07d87c9006a1dfc1718ed584ee048a769c2b31d9f3b1c02280590e421c9c38f881d0f92206c3cd877f0e820b8c13b8ece9da3007c7564ecf808a337c7668cd7003e0dec1bc8e5f087a110c1f18ce91946)) (q (ReplayFast.packedGroup 6 0x1c941cf83b519ae007c02b87290f161fb44018ce119d212244104ce1809615f474d4a258b4e1ad42f4482180960b1c0db869d043a185c3658ce50af618943004725984201140258b4f16961c9415981b7073a1454244847f19d22084651801b12aa0eac66b8a250972338442780db1906100429884dc99c3032407880390a623c641c94a25809615f40e48b4f1696114c22c84dd19ce10041ff85531906339406d862500a2161c43ece690e5120860258b4f169620823a2c6171c0d1d0631585888e4b011402581c9169e2d2c43e8ca3003603d41ce851508e611fc09a87450ffe1c9402b80510756036c66b8c8308021374229874090fb012c5a78b4b073a145423f882192aa0eac66b845b1c1e12e427a8f18901f01440fe872704b61f243b747fd8e3e0142225c44b09b91d2e20284dc8e8314c425c4603892a0e720b5c0db00a1012e670816b00960e7c0ea8e9119ce06d41638ce90c8a06cc10e85a10b3e180c30d860f0aca33947708ce28e1b339c6668ca3055a11b41438a248a871a4c2a6452f8bfa150c34644df807a0e5c1ca84611e31128e2828e0a82d733840b581d719c2012c1cf859f0ace339c6668f1119460ab4776416b99c2012c1cf839d169e30842978cdf0752335c2b48ee702d6181c1ff860f0a9a06dc21a869304e21c3432a416b99c23084025852f19be0ea466b8569073e0e7428a8ccd09460acc0db816b19d20aec659848f0e82137c2978cdf19c2012c1d48cd70ad20e7c6738821073a14546668b4f1696100406780c909ba3c0c62f80e11126118465182ad050e21f23a0cce1056606dc10e8ef51dce186c0dc856918421d2c025839f073a14543a08c830812010c06d83cd07a601441ca8e050a9a1c9c01c86690f9203c443e876f05b2097a3a0cce100960e7c1ce8515169e2d2c2008225019e032426e8f0308be317c6ee80e119c60854345c1fd10e905ae6708ccd184214bc25182b3036e012c66f83a919ae3b9c2b4839f073a14545a78b4b091a1a2c26f8c210a5e337c670804b0752335c2b4839f1dea05ac064884e894733946708c210096337c1d48cd71dea06e42b4839f073a14542398b4f1696128c674857f0e821c3467386450d1a203440d877905c60a1c651803d072e11846f0474199c230840258cdf0752335c2b4839f08020f34641839501b600e4078884e8e1b337c6708c2100960ea466b8ee7073e0e7428a8b4f16961c3426e845f1c0a13d44bf871d893e25b2386c569098610bc3258673072e381401c85db07f1128e670804b19be0ea466b8ee70ad20e7c1ce8515169e2d2c246868b0946137e20484c5079a0e547278e048947338402583a919ae15a41cf8b4b169e0e7428a8ef51dce12343458ce710421254659804503721d2c23980af080205ac26e805109be1ca4393871f0f161f2440d87c10efe1d0425182e5026e0d8c35bc5070e391a2e2b48ec91d5216a42e584dd08be3812297cce11d9a32cc0228ccd0d7e33a415d804b073e0e7423f874b0a2a11cc5a78b4b169a0714297854f0ace15946738ce30c8a1adc672840707fe320c26e80db09be0144394871f0f16206c40b87410d1604dc286834b1c1614c44bf46b78afe203a297cce10d7e33a4025839f0b3214bc2bf870c8a5f012c1cf8ce10b3233340e28ecd1966011435f8ce905761d2c1ce84730a5e320c06d80510e3e206c3988741026a002c05c82210e1914be025839f19c2166430d8ccd1d9a32cc35f8ce905760e7423f874b0a2a11cc5a78b4b0802101c26e8ce51e3e14bc67386450d1a204c3ff87fd1d8a17f2297cb4f16963c6c0db8229044a381c67584550a5e1adc2f98e8b0df20cb418b4f1f999a0714659804519d20aec10e81b71e36339c322868d102620343ff881b0e4a1de40288f1d847e0b9278dc45519d614bc35b8e8b05aa0d341ac86f89d8b33ac31a86371d891fc640e87f09e330f3426e4f178abe111c3304f1581723c4e40d87308dbf07f42ad83e30dbd3c4601780689d7f15a475f4eff99463bfc6664f0f8a5e12e2786c1fd07c6024a785c0d91e131cfc62f4f078066019a782c1b31e0303240354ebf88b63afa3c1c82d0f060be277fc2ad19ce3bb61438920901f168c34687db101d3b5e3a287ff0e493b4e1cf806882d72d3c5a580d501c205ac62f4ecf888a1292762cce50b46338a75ec5110a6d3abe2b285a70c6217b2755c02f00cd397e75584a48097012c6108ce1077e25526efc45d097111c6017806488db11b426184709b63110c01484a50f761efc40e87c90f3620541bd853d0d19361e07a84431aaf04d425287470f161f02538c59b0a9a07bc304822e94770f8c0fe88e89423079c10a49f3805a03bc032473f805a1cf607780668e1b3af467242a38052110c07a837b026a1e640a4c81b0e81012e67082a30292012c301c1d51dea335c2ad8ed319c5052666681c50e7e012c72f8cdf0a9e14e429d80d5169e2d2c39e8cb31aae33a43018043190601d40b18e65080a101c2008e071e06335c2ad8ce31d9e2d2c5a780d502c6101403a84011e06335c2038ce51cca08a410e870d035a36c4651844313e628446c384a507ae1ef43ff87fd0bfa186c72a859900220e6c0a44a1188e61a141ce81490b2e04045388317049e083c50849f3947e0e6c2cb8149148604041278257062e27cc1978a3a8c07) (ReplayFast.packedGroup 6 0xa8c1de81b31e2201a4035821d1e02328c00b802d01aa320c07a8c5f00de02e4399881d0e0a3a3a151c0050236337c0e98cb3008e320c1de8f048237012c659811b008e320c00281d303662d3c5a581b505820b0c11283170566308467484771e020e7c1dc82a319ae328c2aa8dbd005e10f439342a3809615f4002839f077236c466b411b800a074c0d981b505860b041598c2119d232cc23b804b0afa2d2c5a782a3073e0ee466b85551b0e328c01780651be6320c4f9811b18be295c18b806f004a33940f68625002a16140798dec9be732cc025822d0182339400a862501e6161414cc2990269205630e858485472054002804b1e2201a4651803319ae15541d382a28e0f3a3c38387429bdb38343f2481588e60e72381c033077201a2343c7ff0fd104860258ccd038e37b466f8cb3000a39242be847705761c0c34382e30f1609dc3a3817d026a328c079802f024210f425287bd0f7e1ffc3e487e9102a37ca724cccd1bda337c467c8cf19d1390603780b89bf30014025884300ce3c2c019802f1906335c651822d0ff215ec67248d38c1e18fa392c0290e49233e02581c7000a255446c80630772213c66b855519d6234c2bd8ce50da6233c1cd869c919f071c46c81ad119e242c3be82430ffe1fa42c748d3809632cc00281c711b22554031884f0b022d3c71587e90ffe1df43de88cf1bf23394312898511a618ec252843d08820ce46734df98da6396434e864908e6397a467c8cf11b137b600283bd12a937a61de8df89ac7169c2f44d558ade35526abc3551ac5295e0e98e49044e08ac52b4b4d81f62d32670c0050096154c2aa8ce71c7e335a610c1d31dc91d060e38740969b0b4c0a24a57836a28fe160831691a711cc0db89350d3a04bc30688bf015a1ba43738180919f0acc0d682e5047e242a410c3cd07f1200e01983c300d11fe60148e2b1b021c9214cc1490fc5046e14c8727023610f40798d568fdb0b1c17a472785320492392c5551d4d1ae671784dd020610ea230c4611cf91a1e2be86868d130ffc26e40d781ae0152243c2d3036d0ce62b68ec2800b308439280050672121a343c7ed102e37ca243c04b03920ecc77443398d0e3084392800508e60ce46598495009633a42be82c5036e0ecc0e484870f161ca402c80d501b6320c0b18ceb06da05da243c04b169e2d2c3e087ed090d0ce602583b30392011434480590d72015c19c8ca2890f162c2c68487094a153c2a9861b1dd6338a344c473009607241d987290f161a240db821d0e3e206c39887ed0f8201145a684a5094e37fc2708ce5045a320c06d839b0c2e02f452b8a3f06863b62344c8170fda012c15982c719d215f46f946879842012c2c081e11c9d0ce6344801f19ad016e02286b91dae05f2002cc210e4a0ce40028e9b009607240da82c719d211dc46940058672012c6108725076612640e48581073a0f1c0028cb3058a06dc343878b0e5237a4651801b1d8a016a35cc01b00ad1a1e0258b4f16961fb435c8ce90afa162c2c684871bfe153c2a9861b19c633946738ceb0b4e1ad42f4837f1d69001602583b303922d3c5a580450d0e328c01e87f90e521c7c3c5881b0f821fb435c8ce90afa11dc002858b0b1a121c25282b30a9e154c30d8ce3087a06dc76e8ce68d0f011402583b30392006c02b87290f161f043f688170d7233a42be84770b1616342438ecf094a14f42a7861b19c6339c21e868719d61ad43658e570ded1ae640188208673012c6108725076612642c08ccd03c2233c1e38339007a1ae465980fb0e4e010c64181b30eff033c00a472781f600f40d98015043a01b406787f919061c7c06d8f148d7300f402583b3039201140da86b9056633a43fc8e4100091ae602581c9169e2d2c0da81b3056608743fc87290e4e1c7c3c587c910361fb43bf87311bfe1ae41728ce50a7233ac116860f044e18542c78c83059a18ac12b80b919c601bc2b786bd18be0fc42f447f9807a012c0e4805900ae036c74c8c8300ea101400a80ff19c11ae60258dff0b1633942a986151d52339a19cc04b0b021c9424c88cf078e308466681e1076607245a78b4b194637b435c8043190606d40d987c7045a089415982cf059608746748ce5062e15f43128dff0fc61fa43f5881b0ffe1f243fc877d0e4e17f417282e300b2168c675836104ee0a1c0708ce319ce317c35a820f06711ae600d804b03922d3c5a580570e521c9c38f878b0f92206c3f6877f0e6237fc67284071906036c0da81b30f8e0acc16782cb043a183c1138ce905c602e418b857d19d60a1c037848719ce317c67186b9041e39b26f6cc211946006c02585810e4a126446783c7199a07841d981c919660114469805708ee1ca43938ce90f161f243f6877f1bfe33940da81b3056618541718ea91bd9233e3928c21009616040f081c90766233a764c1e1119d3b1606d8c8302c60b140a347c785a606d23dcc47b097e1ee440c87c69d3732cc734c2c503691c9666f87251842393e02581c911b1382e2aa857b0c4a16226eec5a909b91c96025858103c230840e4872519660b1424581b7073a051c10e80d1073e0ed40ac8c8319ae010c06d801f017a015472087308d1300f45a78b4b01b603846418c5f00ea1a2400a83ef07d603fc76f4ce1969e2d2c0708c5f1dee1a22392cc21008a012c2c081e10392))) (q (q (ReplayFast.packedGroup 6 0x328e15d8477125d320e27a83f298bf1c94221879f1b2636343f284a9083616325a7c3cd1c4501fe05c807f06ed2d2e08b81069423154c2c547b5804a1ed2467c55f06f520b622d8396904714741ab816c903b3794006480d901a02e240dc033103315a41ca481780f20292409c6350b3120461378106901b1cd4384480588d21ffe26983f48b1f1cdc3ce458d8b1e14e42c647f98c5e271a3f0c56f10411e5623287948fbf147c0b647dd87a2371a3eac3df06f116762b286310b391f4e3ce87370c5e10823e4cd810f7d1f1666583df18b51f0e3df8555005236fa3dfc5550b111ef6317862719e11ed61ef8e328f5f15bc1ca47a98c5e18b467747a78c6216623d2cd9900191e6e07d8e768f2f139c70b47418aa21d023c5c6ab1a911b7e31086de851f03f414747878d4238723c2c6a51c4d1b1e3638e1a8f0313e46bc46b38d421aca368c6a30da11b3635186cc8efb1a846b246af8d421aba358c6a10d611b3e35186ce8e4b0e9c39247538f2e1d4a3bcc7d50fa51c1e3c587068eeb1e2c3c047298f161ca21e5c7c907951dce3e487be8e731f2439c4771900a1ea239dc8050e751d1e40c87748e23208c388470d90461c323a2c8230f4d12fe41684be8e171ffc38547438ffe204a39bc8110f5d099e40e82668e5b2074396442d903610b2380c81b0e0115163f085448e671f7c2a247318fba151225fc7c3097d1c463e284be885b1ed421643cb8f4a0f2a17cc78705f11c363c282f884cf1dc4133470b8ee6099a006c70b00191c26384800c8e031c0400647078e220032382c6b50ada3aca36ec6a91ca51b6e2ae8e668daf1a9c36b46c98d4a3852362c1c31c591b0e3538e18820f053408346558d521952360c6a70db51a7e35386dc8b631aac2d846878d4a1b12249c6a50d85118635286c082db052c0b642e58d4a1b22170c32b1ab50a8e28d874485330d6471040ad8d4e02b210dc4fd1ae5048615982e0817f118c712407f9e261e62025c07f000a046c666804b038e012c05f807f0c0633a42be8005073a122c66f84730436335c1d38e2b0ff21fa465187ff005e1ef409084a4843702fc03f8005073a124c08d8b4b169e00cc3998eff01f600541ea84611c4904961d387f8817f001403f804b073e0ee466b821b005e046c666839b017e2d34674857d0532049208dc1d31cd102fe002807f043600bc07d801500da046c02583b919ae15541cf839b1ce22d340a28159019a33a41628c830afa333414c858b0fc61fa440d87ff0e621df405f8f1d016d0a660e3804a843700141de8cdf0236012c1dc8cd7073e328c22187250f3620743dd84a508e6086c66f8cd71946110c03f8005009615f42bd8ce919ca308424382d30c2e1c34324869e8437012c03f87f9037239a40e38ccc824b370c090c43d1c49046e03f8005056606d41de839f00c633ac0dc81b70772335c66f8b4b00962d3c1cd8145028e03ec0808e751946110c39287f90f3615ec40e8ce50f76089c25483170a420dac0c0407f823633340028cb31696012c5a7807f008e320c0e38121073a1454200840719ca15ec31281250436337c6708de908fe33a426e85870fc6206c4068e9f1d4a339a10dccb300fe011c641800502420e7428a811b16962d3c24c829919ae00cc39980671dfe030c074801504363bf214cc12100960e9c4aa4125996601fc0028121073a012c08d8ccd008e320c0e382b3057606dc67480c90912337c0338df900660e9c66b41218242012c08d8ccd000a32cc03f83bd19be0ee466b839f008e320c0e3840719ca37146e08dff194610f43f4802f0ffe1df41718277024904866598005023633341de8cdf073e0aec467407f823633340028cb3009604841cf839d08e6145403f8cdf19c237a423f8ce90afa0aec14c8cd7006638fc0348ce70372191434682a310261a1c2c342998096046c666800500fe337c6f48ce919660aec2be8ce102420e7c1ce84730e0a00bc7558f1101aa06e414c8c830e7e317c037802505ca3a7c673845d0e6e1c1c09a47379d2e32ca172c813101a1ffc40d87e90e6e1de42c380b904820b9214cc005023604841cf807f19be3c440dc802f009633346f48ce919660aec2be839d08fe338428a847316962d3c200840709ba339422b8e970c4a0a62382c04b02363334002807f19be37a46748cb3057615f4090839f073a11fc28a8473194603d401481350e861d1c40e878b0e0a205c346864519ce28446418e8f1e1128465a58b4f0802137422a8f0f19d501fe002811b02420e7c1ce851500962d2c5a78499074e335c019873300ce361c5088eff01de086c24b84d3086e24d400a8dfb060e01fa10dcc5f0a2a2d2c5a7848d09be15bc67181fd11e6085610a82ff043528466c38005023604841cf804b074e335c0198b4f16960e7428a873319ce019c6668cb30b020acc15d81b719d212341518dbd1946137c2b78ce30e4e03bc62f81fd142223c26dec4990212111414382ad1232247c235860f1b6313142044d87800a046c090839f00960e9c66b803300d22d3c5a5839d0a2a1ccc67385530372019c2398cb3080e03240618ce5036e00542bd8625056603cc14cc2990b0d1cce01985731c7a0e5422f844d1e311c9e307863a854700140198b4b00962d3c315862519c633942b783ff1c7a376c1ca411b800a32cc0e9811b19be) (ReplayFast.packedGroup 6 0x73c0188183877a01a203fcbf717e634dc0c18cf5006232c46738d3f19da0ee468d8d2d0c5e06d403f81b304d20d546ab81a70aea351422083771a12071c4e889db08da18ec1508dbc86ef33b41dc8d1b1a6e060c67a803119622fdc03f8bf3036a06cc6ab81a70aea3514220829b08da25b203fcce71a7e33b4696862f0772346c66d8cb1030633d4018837701aa2fdc5f981a303e606cc10e807f0c76115c65082c1038e342452b82090fa631da160c25b1c86163203fcced0772346c69b818319ea32c401881a90aea35142208ce71a7e068c696862f06ee336c06a8bf717e6235c0e38d09023606d40d987c519860b04161821d03ce32840238317041201fc63b4ced9962060c7448cf499cf32c40c18cf500620efc0344cdb9962060c67a8cd980623b4a658c183196107760ee80311901335e6e487e50b11332e2178ede83070ddc0778ccb030634dc63b821503f2335c1dc8cca99af34b447383ad1a7e15a440d8e3d19a713e44104ccb9a3600ac2b1837701aa34dc07680ef194234b463b83a103f20f7c0378d72996b03bc63b4c7b8056158c753828318af1e8c389818a913706fc0dd8d3f1c0234221bbcd3706ee005c0198031005e00b468d8cf5195a31dc22181f91136315c0fc8c7b190d226e1cf83bf190e06fc69f437786ee34dc033839f07720efc68d8d3f1a5a1554317811b1a12071c2c687e51b2637243928cad01f601940e7889a98cf01bc63b437786ee328466b8d2c98af06e4035437798ce31dc016806518ce31dc0dc81cf19ea32d40e981d71a7e0e7c03a802d0772315c68d8c590af6350c3cc822d06ed32d66338c77191300b40334c679a6e319c6448f071a353226035808118f632240fc8cb1839e33d2644c06711ce00c410a4c878ac606246c5837a98f70e846964c6798f632840408c67190e0ee41df8d1b1a7e34b41fb862f07be223c22b863a98cf319c643c0e31a5932163178d2c98cf02040e78c66990315ac63fc1b5036606a46ab81a698f731ec06c80810772346c69683f71bd931ee06c808100ce00c4633ccf5042a31960fc883898c720ec4208c61846620e2384c72f0e11317e2bb81a698bb14543d04c5b9d7e346a62cc02b0aae16243f28d931b920de40c483d703e63a4a62bcd2d0c46101c6a14c5181d2019244dccf5102f00ac1bd818b087a3b523e9c02500de0f7c3da8d9b01250ff61cf839c87ef0fdc26283fc8f9300a467347c5819206ca3d6c8991136126c44947a98bbe18ea3ccc22d036d115e11681b288971f243da4377802a034c137835705a9059e21c8651020d02fe22b844a817b012c1ce80bf0f3202f46fc83b919020efc64383bd190a03541cf87ad01aa06e40e98c7f0c5e317c2c68c7b0fd237946c6817902ee14841b084a905ce10f413b811e817b0efc64383bd02360ee46408555190a03541cf80bd00ca1f1c00b802d005e32246288c5718f615f41ef8d9308861f941bb841b0b0902f606a8ae315c20e7c0dc806101c618bc628858d0fca364c3d4872507ae31ec07d8167102e051433b80a9017a0b2c19982a88f5b019401680e318a11ea62aa83751c6610f40148ebb18f51d0e3228ead0d1a1d0c3cf4799817e0e741cf804b077e0ee46438c810f32018c427479993e6314439cc3df0fa61ed205fc0bf0df70efc1ce453b840e16ac6df407f80de00941ef807e8a5f0d341b740bf873a0ef405f441f8b0a1a343a187e8817f0e7402580bf03a627cc06f8e690366087437d8c2103a606cc15181b505820b0c1598e69073a0ee402589f301be0e7c20f852f0c1e2612297c21d0096074c4f980df0a5e336c63180250a7514be0e989f318421ce462e855519ee1f943f18d9310163bbc3da8c5918ce319423b857d0a5d107e3178cdb18c6009420f46fb99b233b46308cb500de1ed40238f150f3114ee63183df0a75107e30d862f0f521ef45ab8b5518c6169c1138cf3062e0f7c20f46bd84e21b7205fcdfb036a06cc1aa821d073a0ee41cf804b017e035402f80ef0f8a2d5c5aa8cdb18c600941ef8d7919de14ec1ff82270c2a185c3078dc7002a09bc18b8cf3083f0dac35e86fb0a4236ec20f85e90f5a153c6c983788a7733c43de84210f5a1eac6c9880b06f214ec29c85fc8f8b0e741cf804b0c5e1f140e38cb10c1e235a3e2cccb0f8a361462d4cb180960e741cf862f043a1ce405d815919a6071c2c687e70eda1cdc12f842506c2356a62eccb118ba011c7204dbd844e0c5a66ec1ef0a99334e66987c51b7a108239ccf130e721f8c4008cdc9c2f08bc18681ed002a041c70ac4cb09a610226fdc39d00c602fa40bc3cd102d37e673a8dc288a311dc42440bf99ae012a05ec0bf08a21ae205dc0bd000e02ea6f9c7e50b0937b61ef88449b8b11941cc4dc38a3a05b26dec57b0f561cdc40587e71b7937062d78dbf80ee07c266eccdd0aaa33de2c68585038e15ec2be8cd3184233da66eccdd0af636f62fe853b0b0933b61de83bf19d936663da83df19d1361e3928d810b093616210858f0f6935e62ad806f004a07f46b9c0931b360de26b2c1591ab714840bd4d498aca18c42cd4ceb87ba38ca674c58f084133661de83b919b10dde2548d8506ed339e221837699cb0f341f94ce386b20c5a670c52102f1337e2a886290b09315e39287b518ad335e06f884e999b1484659c36d0301)) (q (ReplayFast.packedGroup 6 0xe6c44b47b98a0610ac3dc43fd80fe313c65080db07f91e5601c839287fb0ff403f8c4f039234b43178794905b0ed4416480380fe313c65080db1006226c1fe81b90c361e563ca81b900fe01646274c818aae0a8262dc577007e0e625facea3078d226e0008d3f0c6a351a401c0010ffb183c0d947959d2a1fac2c647678f1e0d923a5c76d04b51ce60f883168a7f155c2bd862519ae0a8206bc0190086035a242c1cd1cd1117e070805888a7122c1da839c889f00fc1cb43fd80fe0ff462740fd890a11fc26e4001800234fc03f8c4f01fa0ff61d88d2c81fb350c0008d3f1a5a03f403f8c4f01ca016474a87eb1bfd0a063f58e9500b1000603f8c4f0002039469642678ac63a9a001c03d0f29000600180fd1a8601fc6278bf717e634b43138267000201146618ecd1a6e0ebc02c87210e46113c6c98dc90e6e346c1408cf50bfe00dc6588c76850334b403f8c4f1d9a34dc1d787d508be31dc65680750501099e6a180031a5a189c07e807f189e2fdc5f98267195a006c028871f0e4605243b6853f073e0ff41d783a508e634dc68d8ecd08fe15a4661827901ea04d422982b3072e06dc01c803f043a31dc67a860183f2096a29fcd4301fa01fc6278267195a006c02887230e6e1c846e48d93000634b43138bf717e6113c68d8cb118ee117c67a80370bfd117e03f8c4f0036158c0c58ea703ba0a2469b8d091a8a0eec0ea8e90889f1c8c39b87211b9234b45fb8bf30ad20edc1ce840108420f5c7028dd11006332c67a803908be31dc6a285610541099e696807f189e2fdc5f9853f04ce005c00e801f003233d468d8c770ad60edc1cb844f1ba114fe03f8c4f075e0e9462d8d3684cf350c0018d2d0c4e03f403f8c4f00aa1c843918d930eda1cdc29f8c7700ea00d4133801501f6330a29fc53f007600f467a87d51a3514fe29f84208bff0744640453f87ae0f7c68d85691005099e0938d43000634b43138075006a099c0db81b3002a074413781d505aa0bec183821308420f5c055427988021d2a133c0351a86000c696862701fa087412d81f3017303ac73d400381fa350c03f8c4f1942010c11080db0006342410082671e26075405c806d00de31dc0da81b3058608bc0f38279006a02ac1eb8d2d0c4e1ce402a836388420ad639b872284f332840018d0900fe313c6a1826703aa3c4c02180db044202e40378c77036a0b0c15981b31c02330c0a4820101fa32b407a80510e42364c09a8473073a0e7c1db83bb1c2e346c69b80371d4e158c67a426780063424100807f189e036c02180fd0ff9080603f8c4f002e007400d8cf5195a002e0ed856b053606a2001c07f189e036c07e8d430016000c00f801b1a3632b475f8d3704021c7c02c83af1a59080603f8c4f01b608840218f1480e30a14678400b9a862fd407e822100fe313c06d889b008635cc390871f10161c8c3b68f13017602e400580710402189c69642019b92096c12f853f063a0d8c28686cd105e20c43b3870d0eb2080413c815f03160ad429e82668a7f17fc29f8600913701fc62780db1a86088402180fd003201bc44d8d7380fe01446274cf78ac60de2678c561031533be14189b88fab158c3ea4ced879e16c265ac26905a91dee3bd82e28e7301fc62783a51dea346a1e2c3b71d2103f66a1807f189e03f439c8d3f19da32d463b8037078933b61cf81b900fe313c0de8cf519cf15ac2cf4cdb875234da65ac7391a7e005c03f8c4f038a06f40708d0919ea380401f8cc31a36011402987230e6e34b4658c07f189e038431383df084127461dd859e91373c5438f4803876e0e5239cc07f0392313a07ec07f189e03f41e2c1bd19e903f60dc807f189e2fdc5f981c9190234fa03fc07f01fa0ef439f40fd81fa34b403f880318ee038c1e28cc31a3600941ef89d11e0a32840378047078a330c63b8f1100d232b401880f519ea07e4395c7010e56024a1e2cc7700fe03f44018d1b11360e7c1e28d2d1a7e038c39c489b98ee01fc07e88031a3601a40188cf5042a226c0fc8d2d07be0fdc4d440fd81fa074c6844c6782921d6a3e9c3791b0216221bbc0e900cd0a8601181f9031107760148283031503f603f83bd0fa6073c67a80fd050632b403f82851a8a38fc68d8eab03ba34fc0e38c851a5a0e8c2c687e51b261ed465a40fd83ba34fc3e981cf19ea071c07e807f06ee346c1508cad08b6047a150c07f0fa6073c67a81dd1a7e071c1bb8d1b1c7e3514150855717ee2fcc01386c50eb61d846e488090fca34b431785870a8215ec3308d43087a3a341ce8407072611fc2458ca107fe330c02384dd01ea1c041f78c668fa703f47888cad0fa60a1c1418d4519ea00c452bc57503511f4e0ee8d3f038e01a4150c0330062346c1bb8cf483bb03f403f8bf717e60f140eb81dd1e2233d47488cad0376351414489bc81fb01fc07e82a11a7e0f140eb8e90854301fc07e8e3f1a3609dc0e38377054233d21bbc5550056062c6e48c850fca16341d18d2c81fb09dc16b807f1a8a0ddc67a82ad037615843e981d71a7e2744642839d08fe12142458d2d01fa346c01583a30316276e6e9858c81fb01fc1568eab01aa00bc6a28cf50ac209dc5fb8bf308b6383c1e684dd07de31dc08e802303f203f40c582a90ebe0bec3b682d504b608740db49d1877a01fa3e9c07f077a3c421bbc07f0543) (q (ReplayFast.packedGroup 6 0x5f410e8f15002e1cb47878f210aba06243af876d101e096c310862d176d1cb6189817d1e2a0c0410b84db029a13240a78de307f61cb4407c0e501c22b02396c14f029a378c10e80170e5a3c343108f2b101e3cb2742c2c51d093cae310814f029a378c02a87210e46364c3b68f2e9e1b08745688b9b03fa0f8c4d481d117ba18ac1d582c08e5b053c0a68de3000e3cac02c87210e46364c396876d1e622b447868b9a9e631884797c25b03fa2af42ad8f1d06f13cae0038f2d1e562e6c1d28bb69e5b2af41d28ac09e5718840fe825b0ed61cb478e80929e43005c7878ab516ba0384310825b0ed61dbc3968e9500a2001c04989e387c2012a0becf2113c605f41808313042e3caa76bc5071dad3cae78784db09920fe402589f187c223a24f1cf2d02fa0c0418982171e2a3c8479585a31e1e18842ae86db0ebe1fcc2e383e11e3a3c3c78a83010626085c01e81b311e22c2c180830f0c7607544efcb71054e190e14188e082fb278c1808313042e3c547908f2b1e1e132426884db09ae1e2c53b81b30b46188455a855d002e06f40c4875f0fe6171c6e487e50eb605240be8ac903aa06dc78e8ab9156a0c04187803d0ad22ac4153854d0506190c4ef87d90afe17ec56c869113e105f62bd8589073e0eac1d98abd158a00f4229839d036e2ac45598473056601140be49e386020c4c10b8f151e423cac78789e3156a3cb42ae80330c42168c00b8f2f0311278e26484db1e2a00cc1fd83010626085c7908f2b0c42168c7878f2d13c6157436d8f2f8ebe1fcc570cf1d0b8d278e019814f02962d1c1f189e31352088402e80d315c13cb60dc81b29e573c3c5ae81b315a2005c0dc86db0ebe1d8c3978e951e5600cc54f80e1176e0f84049800700a13cae56884db09923ca61fd8b9b1e470f8c4744f2186020c4c10b84db029a13240a78de307f63c845cd8a3b15a13c8626484db029e05346f183fb1e2a0c041898217036600ec018814f029a378c00b81951e423c8c54581b9029e05346f181cd03a22db45c9857b1e4e1d0443ec87d08bd3c9e1d88b8a9e4b122416a4f2383fa0f8c2ad86df13ce1fd46e7837906fa044c53f81d107562c42790c031029e05346f18017157a29dc0e681d115722b241d5857b0e822b043f28d9319d53c3e7908f0f15993c860fc81fd16b13c7e19f83649e3b3c741f083dd15793c7656083e317153c6e1ef8bb299af06fc66b8dfc9e2b05340a780149e1f07ec55a478589f60cd43c241a5853a0692785c09102ad3c2624f88889e0b172c2eb854c8f2315bc2b68466857b0cec15e83650eef1ddc3c84f038d5616b426e4eff8276005277ec5050d46139c3884ef1885e12b42344eed83da08ba775c5d50b921532336c6670cda1532774c4e71da53b862738ed31b22148a76fc4e71da63b766c885249db3134c26684969daf058476acdab0a453b4e193808702ad3b3e1d283a318993b166888c3907623462761c0c90c1e08ba75ac6e71d6718341ae869e9d2f13dc74b4ea9886e041a753c3311b293a962fb8e9f869614343674e9b87aa371a6e9c1091ba53a5e3788d949d1f13b4358428b8c9e10ea0fac1f5051536de0578db68f0f13b43c34e7d8c1e03242044e778b660b92736c3d50186371a733c6911cbf17642e6854c9cb30d043664e57864a196c3574dbd866e36f2724c09b1c91394e0f380c90c2e0d741174e4f8bee1b3a724c0950029390e1e484be9c8313341fc4e2d8ade0e5a713c4d307f136f627b8dbc9c4320ac3674e1d8866041a6dec6ed1b79386619584f10b661ac270bc18f1bf637fe35a82129bf7063c1544dd38cae0aaa6dec5dd1b29366e2ef809f042d1d163a283e49b0b0d2c3668d739a9a05826a2c59502a9350e18682129a7f0c1c1094d37897a0f9268dc34f045d342634286cc99eb03141174cf18ee21d3a412c8250ee20f9266dc21103d617a23d7c467007a1eba656c56d0cea152c2f441a38076068a650c1270cfe0b5263bc5630541313e01881a697ef15a4778477b80e20a143bd416b808605aa5f9c1dd0eba0162467c02b00e2362c756480381ca0162005c01d01c2391c64040018016101c00044658fd61622227c447119d0ff613b818a86d30e6c0a2428f80360ea475342018506061203fc577089d002e03f8c4f1942010c06d880307fa34fc2328d09040207546a18d45001632b41158cf50ad6166a115c1bd0ac20a24678400b87fa34fc2328d0900fe313c0058cf5037a08aa005c03b001508ae1fe8d3f08ca34240ea8201100601fc6278ca101b6010c11587631d2a01541cf85a08457200c1fe8d3f08ca34246a18d450ac208040c482a118ee00d41fe8d3f08ca34240ea880300022fdc5f988d7046e093446388cd0456089c1b4828f062d11961fe8d3f100601fc6278ca101b6010c0e28d8519ea00746b987211b2637240388d4508ca34dc68d82770506158c6568cdb023d205e2b188169b0b0ff469f88030ad6351e0e8859a88cb15a469b8283050a32b46a28465007a0edc1cb4d438ace07542cd4cdb80fe313c00f843d08ba336c1bd4d3780fe313c0e2801d01b6010c02887211b9201c46a2818b0ac6346c1db8d5898ff15dc01f8c7e9a5b06cc642cd5703690ff61fe807f189e07244018c8511ad33c60c58cc38ec63a5402841a9807615d415281a8996318bc2c6489b910e) (ReplayFast.packedGroup 6 0x2bf45474b35800e2aac3198725151629dc26d84c9151e0fd431783df01c60a844474afd8f6a0f7c0718ce8944b06fc640472594ee001c189814d0602053c6f18211150607e40df853f153e169c392887d8c662aaa392c56f029a053c2f68a8f0c5e27f41c18014857305340a782b90e4a29dc5458de3150606fc6408dc90fca053c0a68de3150606fc5f5472583921c9455e887d0b1a18bc5c5487d839221f2392c1c90e4a28943f58e9506f928962c6862f15811c96392814f029a378c0e4845f1d2a1fac2c687f78c5e012a392c1c9190214fc3b18dc91d2a1f94392858c8b17072456c8b65001614fc0218bfd080e2bf215cc0070b16072415c87211d2a364c3f5858d144a38aa15cc58b03922cd415c8d930fca163470587258c5e2b045db80d70fed0ae60e4801f0aaa1c941bd8ead087a0ae455c87b516e10ae622f8ab105722b522c5cb350aaa29dc54380250b1606e40df8a8317b21c947568a7f03522a8a5eccee5154e15f46c987e517b216122c5c58b0af615f454f8aa7058e3b940db8799039a087453d8a8301b207e464082c10ec6373c512458b804a15540a6858b024a1f9453f8d931b920dec7568c77087a2a8c541829f0076048a59ac555029a071c59a858b024a1f943f58d931b923a541be8a7714fe009463b837b1d5a2a0c21e8aa300760a940914b35838e2cd439087e506fa2fae2c68bd98c5e2a3a59ac1c7029a053c6c98dc90e4a28942c687eb1d2a0df453b8a7f18ee2a0c01d801486fb016422f837c944b15f42bd85550c3618bc547801f1da20de41bd83d7087a2eec2b68b3517fa28946014b358ada192419c8bff163b169c2a64b038afa162a570c14d0296122c0a14a718d6a0c4c18087050be628060cd821093c714d41b6817a90e31e8c394845e878b15943d341a58782167a0bec0e307be21b2003c0071e2a069454d803106020c4c10b817d172e2b347878bb30992136c1fd83df11d1069600383010626085c78a817d172e2b3400b8a0116b200ec0d28bd903920eac1e2840717d618942bd844b17650f1600383010626085c78a817d172e005c5668a0116b200ec0d28bd90756072457b80d70e42364c3da8bb2834b2e5c5008b59034a278c1e241a58ad6136c1898309037207145be81b3034a15342d8845714e10f165cb8a0116b20f143908d930ad621c41dd81d10b3d21c658a8b9717963c6c3e443c581c20f143968871179528060de8c770ec63a5422f89e3874a2eca0becacd002e00fc019803d1e1e2d6454d8b15037a03840be83c517961cb42298b3490e33b3459a472d808a01421e2c45f075e2eca0becacd037a1c846e48189190208042b08bd916fa2fbc0ea83c4800f3c541808313042e001c39683010626085c78a800710e205f2049c06f01b2024a438c1fd06020c4c10b84db09920fe44f88a8e90171164157472d82fa136c264803307f600cc0fe872c82fb136c2648a77006600c41fd8f0f0e59001e0038f15002e05340a78ac10c5a03940be8de3157a3c742ad83a519d20de20bec00715820394316804902fa3c5400b814b1e1e2ad42ae81bd10161d7c3b6826106c2101c078817690173c3c0c48ab486fb03945604007800e05f478a801706fa0f8478e8baf007e07240b5c04b19021d8c74a840702d62baa1bec4db09920fe407081fd009205f41808313042e21b4150c40701e1001e0be8f1506fa06f42ae82a10ec63a543af872f01c207f400b8051000e010c04983e10fef101c575437d82fa07f41808313042e136c0a684c9029e0df46f183fb0e5b3c74474437d83fa0c04189821713c6136c26483f9009618b4501863516d10ac61f18d78834b0c3c26b8ee5034905f61808313042e136c26884c909ae1e2c39681b9056206f40e481c502fa0c3c26b8ab515922ae42b58ee50fed05f626484db1e2a134426b878b06260c240be872d03720ac40de81c9038a0df41fd822f0602085c0708f1d03fa032443647f58fea373c1bc47f78a9a06960d2865486fb0c3c26b803f16aa1fdc5a142b18e5a06e426484d109b6135c3c58f15061e0ac41be83711e4206fc0dd8a97150e1fde2b48ee50a9a0f1432a437d856229dc0fe83010626085c184817d045e136c26483fb15160f8c0648f2f10d90ac6189830902fa08bc0768f1500623c3c26484db00660fec1808313042e1cb457084d109ae0df47908abd037e06ec5c98b6d184238041588ba316522e3c24b847714020224438437d862605f478a80311e1e132426d803307f600bc396821d002e0c0410b837d156a0f8c791886c86fb18840dc81bb1e3a156c2d185c70fde1fd43fb880b1b9e1c4c2fe837d031a15fc08981b516060b1c58e4ae189b613245688a9f03fa00cc794472d862605f410e8f15002e0c0410b872d1e1a2b8479081fb0aba06243af87f31e562a7c0198b9a9e573c842ae81fb0b4618842e38f2f00663c72570c3010626085c10e8f0d09b613241b883fb15c23cac797ca7701c62a3a795c031156a3c8e071804a95c3156c00b81fb03121d7c3f98ae11e462b42570c55b06e2168c3108ae09e1b005c78686211e5629dc0198031157a3c3c55a855b04b60624796cdc90ed53cae31081fd04b61dac3f88dc90dbe1b6c790cf21007e00cc5414f21951600c45a34f0d89b613245688a9f03fa00cc1fd8b9b07c626a402e886c8e5b))))) (q (q (q (ReplayFast.packedGroup 6 0xc2426484d702d60fd400c81d51cd206cc4e88ee5045e125c1ce87c50572203c3328bab165a11445df4665873e19945cd8b8f17462ca43138477113618dc5d346658cca37b45624665873e199456c8bfd167a0f7c3138053808a108415a80528ccb0e7c44883df15a22acc3138477113618dc56d42b989a2135c24b84db09920fd453b8a8f15162a047978a93154e0f7c23b888c8033001c2b28019073e1ee40b5801915562e9c1d28bc280a301445c783a5175501461d483af171500660b5814f029a005400389550776199400c863715b62e1c5ea81c506fa1c8415c8d9317862e9c5b483df00761f2458f401992aa0eec180830900320dbc26484d10a6e052c0bd40198cca25541dd84db099205ac1fa814f029a005400b800709ae006455c8abd158a07141be87211b263ab456a86b514e232b408c8468803319940b580070aca00645c58b71038a0df43908dc901ae351c02540198cca203c4aa83bb09b613240b583f5029e053400a8017000e01445cd8b6d0c4e07141be87211b921c940e880190f8a218a392c313060208445a385ef00e21ad45cf4051800e1594189830107be1c945e780510c4e27340e8821116a207e4501472587be005c52f8627170207141be87211b261f543e48b5d00762c5a332c4db099205ac1fa800714ee2a3c54f8a8b0c4e0f7c3328a5e8c8708442f7445f8a1a36121b1c36306f905ae0038565029e053400a83130602378c1db803d04221c9440786430e5e05ac43388e703f2012c22f8b5d0e46189c39b80910841219e180830f054e2ad45588ab905062452397c1d50b3d190e00383010626053c0a68de304221c9440783b7073a11cc00a803d002e190c5608ab515620ebc0de8ac50d7e3b3456c8ab3008a03d4396822b0e3e2b540a48e91026a075415d8ab88c87134426d8409029e053400a803d1bc6005c180830f0c86012c58581f90e5e38044ef472f837a2cb439687211b92080477a81d516e1190e0a7814d002a00f46f18301061e0ebc39781b70366075415387f916a22c3c5ba81f90c851fe6184830f0d7e3b3416a472f829e05346f180c90e5e31945ae472f876e053c0a68015007a378c2b286270e5e07e45b487b98c6e1662397c56510e618dc3978859037a06945a8472f86020c2418781d5035a0a9c1b7886710ca21a416c8b868e4b053c0a68015007a378c1b88a77151e2a7c790862703f21c943328bf68e4b29fc180830f03aa2a1c153828313d6199631b8aaa8c032e2c5a386270c01162e6c587d4884b3a1459843d98466090443942b98e42372406b8ba682d706f40e28b4281af06f463b40518372166a005c00700a2169c005839f06260534180830f09ae053c042856f1bc6084406b8a7715062a3c0fc8023037e32041d6875f15261cbc203839d14f6122404983d70a9a0e442f886650ca9035e0a7814d001602146f1805103920ec45608e9902d50146005814d029e01446f18085810a0eac7934085951e0e8c54540518016052c0288a77153e2a0c547862503f206fc64083ad01c61d7c549876d04c20d840bd8535155501461d981c907560ec44078b8b17562b0474c804b19021d8c74a84530e5a2cb200cc03b160e038400c8b9b06260c241178ae700de010c11089b5032a284c0858e0d0e420142005c0850e4a072415c8007101e002c53a8ac5158218bc57e8ab50aae007459a87210e463a546c987370fd616242bd857d15a2162c244839d076a101c55e8425084203c41bd84e107b21ee444b400b89b613240a7814d0016378c1fa80070ae21c9400c880f010a072415c801510e2169c2f685e903221fe406b87211b262c8c56f862f17162f0c22786b517752b7e15088628ff316045d583c70ff121c615c8725101e002c438862f029e053400a84db0992378c1fa80850392235c4b08191012223c2438c14f029a378c5d58bb7171618945ff400b8e4a0ae44388b39001521c6392808503920ae45a8804b0c5e21c45ae857b08962d1c1da895290e3012c31782b916a21c9440780850392035c3908d930f6a2d1c1da82a1110d0216392800705722f640e4814d029e02145d5800b16a2378c5c788710f69002e0e4800b0a7e010c5e7840715dd021600382b90e4a2f6430d81c90b02052c59c8beb0c7e02145ae804b0af6112c5a383b50a6a05ec1b68ec8810b1604003872505722f645f5863f0c36203c59c80190392136c0a684c9029e378c00a83f500762ffc5cd8b070af62b7c2c48553173e1ad45708d791652011439680f50e4202147064d798ae206540c886750a9617c2042c08511a12b7e00c87e50fd6364c74a872d15c22b7a5ffc01903922ffc3f287eb1b263a543da872d15c22cb25ffce0b1b322eda5f5c61b101e2ce400c81c9029a053c2d3863301ae1c8474a8d930fd62da42b88de3164615345d387b50f7e113c2be8bbb0c922efa591c14d029e378c00a803b16161ed45834adf829a053c5918b2d1bc61ed459440d78032035c02a804515c22b7a59cc1c9001614fc021804515c22ce456fc40715bd2f66407861b03922b1457e8ab5003a2cd474a87eb0c3607242c64b3580aa011459a4afd839205340a785711bc6005455e801700762ac457e872d166b2b845594afd8e423a546c987eb089e382c3df8ad515a215f42d38ad90c921532392cb35153e18943928a8b14ee) (ReplayFast.packedGroup 6 0x15541bd8007089e21c45ae8b6516c2169c70848719b921554300872e800b02ac1068004901f0f5c407886490cf0a04705486587e22e2a42dc4d106120c3c26b86550d6a1b02407c55506f11f562d386d30c6618623decd9f0d61180600381b90f7a18043ea81c9037a2d52300c7bd0c0206e40058a970f7206fc54147bd83721ef43eac00b0f7300dc3dc47bd8c0206e43de866515551ef60dc81bd16d219962b286648e1f1c3c78b47b98ae208340d346018c021e96016800a8e4b0c0426485ef0bda15b4343460183720194077800a800f001c5d9428f86260c040a780a5015200dc1094007800e2b34147837d80723c52147c37d16b22e5c2b1802b0992136c1f9860115ee001c5668301029e1c9406a87b915360e9402187a500aa1b1439081f31b263724055837b031600d421e8277162a2fcc147844f16fa2f2c5f785f31b2a052c4f147b986260c040a7802d042602aa3d2c37d037a2d62392c37d000e2b3418983010e13084c22846c58ac600ac72381888c030df40038acd06260c0410980eb08a3136c264814f0152028c01c83f286fb001c1b18acc8397072c02c4363806e3c52043c08706c5001e0408006810f021c4d442f78a1a058215cc58f06f1096e278832b0d6105f60a581768247136c268840881af00843d2811480c3052c0bc405b8056158c3008c768017002c003812300c2016c5d781d71a91016e005814d029e035c0308ac1024605f422b8aeb01b2002c2c58b8b000e169c26d84c907ea0c4c18084d704221c9402581bf1e2a26a4017837d134e016c1b985ed135615b4237417d8016162c0308ac109b613241fa8313029a0c040a781d3039e0844392801500962dc4180830f005e017458582a711d20a0c044886480c3136c264800b0b160fd4189814d0602053c12d80e305ee075c0e78211002a0174030845102fa0e8c15c883882fb2e4c5aa81f902f918066c5837885ef0bdc317800709b61324005858b07ea048c6a481b304b6038c189814d0602053c00a8031042218046cc803105721ef41be89a68c0318bc1d1860f05721ef44d742f7800e136c264800b0b160fd40918d4904b60c4c0a68301029e2e4c1ef8015006208445aa81f911d1096e091800704b60bdc6a48ac885ef048c12d845703660874005814d029e035c2c58abd074618bc55780df029a053c00a8ab5037e162c55e802b0aaa18047728ad90afa1efc3f287e71b921db40c5825f04ee0d8417b4601805e2ac455a8301061e2ae415382831372017c42d425b8016162c55e8123000e0c04184830f0296075c0e981cf15922ae455a862f07463c54017805d00c22ac41538283145205dc319836e8247002c2c5814d0e12096c0dc81d3039e1ee43008ab515922b4455e8ab90056155c1d18e0b0fca364c6e4837b03161b1421e8277156200bc09146018016162c384825b0372073c3dc83010626084426d84c907ea038c0e7858b09b60534268814f0296005402e806108a21024069821d0c0205f41d187d48f732b045c58bb7175e012c63b857b0c4a15543a5cdc90fca161a12dc70909b61324005858b07ea0c4c0a68301029e096c3dc8ac1176e2ebc31281b3002a08740188211009606fc51289a90ebe02243a547b9801605340a780d700161c2412d84db0992162c1fa831306020c241088f15002e00bc0d9821d045e1ee40718601019205f2300cb93168e2e6c3de86011e5a28923dccac9157a0e8c3dc47bd972606fc5a3425b84b61c942c582b90f7a0e8c56487d583f22d523dec58b057205340a78015002e00bc3dc80e303f20f7c5aa87bd19d238ca3dccab515922b445588563037e18bc2bd87c31c161f946e4872f8226062a384c00b06260c240eb81b30e1208ba392cac103f2012a15cc2b915791c261df8f008ccb18dc2cd458b829a053c019801488a32214048886a86fb018402f836390c2024442c42b983f22d1a12dc14d029e035e018801480b718cc5e14053850a268a00cc0c901e1002e005800706260534180814f002a005c00c8ac9152e2ebc40782b917ba189c06b856f1bc600f41088b55162206f40fc805306c611445e3837d0e421c8c6e4876d0402096c5bc821d036e0acc16282c716622f9423b805a88a30ed4473436387ae053c0a68015007a2c446f18b5506020c3c1cf83af08160e741c88bc708b212ac5f082af051227a2029cac9029e05346f18b5503f206f400a803d1622203c5d7801700a60ebc5e3845316620114396822b0e422f846e48459030a044c47540539592053c0a68de316aa07e40de8015007a2c444078baf002e052c0298b3106fa1c846e482011d0a2de206bc00b00322ebc15c8bdd0c4e2a5c4078ac9029e053400a801717260e941ef80d700a62cc206bc14f029a005400b8ac9175e035c5aa83df074a203c2428b79038a0d8a15cc00b00322a5c4078baf1592053c0a68015002e001c26d84c905720fd45c983df01ae2d54228845701e22112228c5a70ae2064422840d7874a162c06b42b9800e169c00580191592053c0a6801506260c042b78de304222d540fc82b908a317b43198be6857300f45888a97101e2b2400b83d70716101c0788af310de010c0378093021a1c2200cc00706260c042b280190b4e18c46a481d1042217b47738e3882d707546a44019800e15940a7814d002a005c26d831309a2)) (q (ReplayFast.packedGroup 6 0xac67b44e989d2395a562c3a91da1113e014844e905b00f44164a7f8a3a29fa3d3c5710f4d0f162b983c4958300fc62f4abd86623a5a55cc03f1cfd2ad61a58d4f1056143454d815f0cfe049c24b4ab389c6103c2924ab189de3c2a557c4ef06ca35bc7854aa79ba235541084aa38a1a207c6a7882b02c22a7e1108e9e95370d2c3664a8b865613c46b68d5102aa374c1704a878a123422541c4eb1da52a062868d4f1056057c15d86cc8ff313bc3fc4a7f86b603440b64a7b8a0a148a3f0c7e107e929de2a686a904da358253ac26b10f929c637486c29453146c1af80c71bce180c3e44a238dfe3672509c50309ce148a4f4cac7158a1372411c13f1045278e27a853681af01bc06b49df879a13f42f383f8936b148c4d7ce090d99226e28f835f0d81225e30580ac911b0c3417e818f042521f6731822e90e70ccc6a182a890e313c40ab486582ae206e3a988290d61205e7328408902b179c36447f98112055a3efc5b30c791b661ae860d0db11f261af87de8f4f00dc10681aa8f4b0fa41f684dc8e5f073477247258ada2c7238fc0eb1d39135e6c98dc9102d0f1601e8dc48457154440a42018df614541df85691c7a206c27c842f1e31077627c83cd199505ae2b68ec6810b0a240c54007888e0a244dd4005810a00141158a93151e0f1400580071df22a2c1d081dd14f6037c3008f15040200d45418a7f18f605ac54343c5810a001411586011e2a2a4c5478a97075a18bc00584c909ae00e401a8a8b078e29fc23487a70886292c3e1857d0af62a9c54f860f058e06da0eec26703ba08ac0028a9f010a2a4c0058601000e132426b8a8f1e2a005c01c8035006e2a2c53f846915060e842218563190e0dec1e281f31b262a8c3f28e0b152e21c4555426781d6002a115c7a51e2901362b1804c8247158c01583c4810b02141de871e810b00143008007001602141cf83bb076a2a3c54b8a8b0c5e155478a8017006a00dc53f8a83078a2a8c2b6812304561f947058589153e15f42d3854d0c922a9a115cd931b9238cc1be83d703e602a2091c007000a1804042839f076a2a2c1dd8a970aaa3c5400b800b006a29fc01b8a83078a2a8c2b68a8f0c5e0534724809d02462a7c2bd8e0b0f861f9421e8dc9031609dc2f986790d6a152c31f8724824700140058601010a3c5404e814d1c92001c1cf83b515160eec54b8555002e00d453f803715060f14551856d0b4e21f42f6408584ce002c0758005000e02140918a96810b002c0038d55010a08aa133c22b000a002c0038d5504ce021454b42678016159439782670b311cbe2b2800b006a00dc35f8aa7150629fc7668a8106020c3c1408a870ff20a9c15d8283122108ae002800b000e0c04187872f152e15947668a810d7e2a9c78a8281040200d454387f9150629fc153822a8e5f0014003800b151e355454586010c5e3c542aa872f0fca16242be839d09122a9a3d3ca8700160c041878035006e29fc1538a8303c233ba397cdc91b26155400b8035006e0dec53f872f15051c7e39f800a809b00ac02643c5889e0a2462b437d8056158c0c44267829e028c2ef80a4800b001478a41238aca1e9c091420183a21ee20eec14f029608b4069404d86f2362c0c44005809a00140058037006a00e4300800706fa077407283c503aa19945e141dd800e00140058035006e01341be8039002e180438f816b10ca01643908d931b9207745b68267168507760058039006a00dc180830f054e135c2648469002e001c0ee8b47089e1f245b083d716d218dc35a8cac83bb180400381dd040201c40f98b9f174e21c631b870490cb2e3c5a88b750ac62fca0eec56303b91d76089883c82d718040038313061207540b581b3045e1f1441b471f809a002c01b803515fe00e45838563002e0014300800709b6134402c87211b26372467b818907ae07cc7578051015110963948058878b2e2c585804b16e231ec5d5437d8aca136c18084d1061e1afc76683bb078a0a0420482a70ff206dc064884301ca2c2c0258bbf165a2dc4115c2830576288a028c0eb08110136002800b006e00d401c822b009a00140058037006a00e400b80070aca18041d280511616012c76682810ac62cb45b8872d0eba0772026c3a5000e15943008b0b009a0e941cf839d08e6014402586bf1d9a158c5df8b2d01ea0a045b881dd05761d6c0a48134850307544e8422b801600e411580e5171508ae005803700722d1c01a8b07000a0e7c00b860100a20e7423986bf1d9a2e8c59480450e5a03d4115871f173e0524748813503aa0aec5b640058092001c0058005073e355404280050016001c1cf8d5517260e945d74005800a002c1be8b930c02052c78a8035006e2c445aa856305022fcc4328b79008a1092432c00500160df45c98f15006e2d542b180351622007c30080550e42364c6e4872f06f50a060728bae800b002c0248007029e21cc1408017003e007443280048503002c43982811e2a00e45c5480f81b60152140c87300160a0443880d51e2a00dc3008007111a1f946c98dc9101e02a40f98dfd009521c620380db15d50a060058f15006a21cc58586011e2a002c01b828110e6001c02c87211b263724407844f111a169c0258bbb1bfa15b40f985ed0c3621c2446ce0b176d21ce072862f0c020a04300858c90e318043df857d1c16) (ReplayFast.packedGroup 6 0xcb47a4834f06de26b45058e7b014606d40a781ed1dda29b458786f49717093c4be4b0f8c6a18cc3048197161e38da536c6a91715282e01a8037055926b6040832d1e9205fc06a8657135a27641278a0919de282c5364cef861a07b405180351bf529b6054832d069e0dbc53681e10c6e164c31a822f19da39ec01a8cef0a9929b61a7832d052615d40ca8e7b014608bc0a78f5d0c11282e1a7802d1cf6028c3078eec94132ffc53649d99e66282a4d6c17f141226b45ff89d89413091c47749d5941226b412789d49413091c12a8a089bc313e46f04f6786be147c6f384950f913d962cb863e98bf0d7c09f8c5e9ec710dc26e4f619c5e19ca7afc40907a61532650c50d069632827aec6a9062d32866a7882b19413d6e153857505553d061e684090c0e3d027acc5b310412cd61348b34977f0aa42b88bbe9eaf0dbc1a881789eab13f42ed82e499a716cc6694f53822e2f927a8c11705553d3e41083f31e9b00e473d4f4b8a3205b26aecd5d05c13d260bf8907046a23ba7a3c4f907e53d160bf88ee9e8714a44184bff97fe2c4270bc3530dd20dba359c7530d651ce61a98e1680fb136403e83d30e713d062a68f051e7f15cc1f94e4f8c0a393a79ec4d5098e11a270bc6e9195934fe6b78364943f1fcc3f3417f9d3a05fc1998a1f05de063c69f834f03ce0dbc70b8d6b042609b42f185e70d6a0ab438f8f3b963a08ba69fc17f0666287c177818f1a7e25f412189069a7f1bbc2ee8d2d9a7e0dba50fcd2d143d1326352833316b2084c264829d05c932161cc8c5b0072084250fc17f0d4a035450f806119093c2e199819b1e15287e46a817f06663cac1a8836f0dde287a79cc51b0d3e1b043088b509e6f02240a94a1f8476095450f4f0d86561fe26d4c32b1abd05fe786817f06a23caa6cfc5df0c7935e672f8bb7976e15326a6c34b0a1a367c74f417f82fe3c32613cc4d037e309a0bfc17f05de34b617481b482ff05fc7954a778d521aac2a6417f866605fc1b781e7029634b40c7821314ee36a437a4d2d866605fc1b78d4d02961a9c696417f82fe35e44a14f2386e6342a787c0811e1d35e67918d789e6b38a418b4f2385de3c8a432c32b09e22192799cbff10e11ace41486b29e6300b40324f2f97ca370a795c0d502f13ca654481c715313c761998f1c9af32604791818f06660cac6bc8adb054e195c08482e11afa357a6bcc4f106560c344468d6b0b6635e2793c0db18513c8e483823b11a93c8628c869c9e3b06742b382a8801f003c0694f1b8876137278bc50b06962a1c0978d9e970f0d1c5c34f0f8a5221c2786c17f12853c2e016821090e706744394ef9802205126a6c1e71b5a1bd253bcaef0b9a29da5eec6a90a992e1e2fb8b871a9a3a7a0bfc36102fe2f72768c1e71b593b1e1ad8d6095df1764577417f81aa3b1c0f3817f1b5b0d6c6d64ec7847e241a757c4ed07c21ac274ec0d50301399e0848e669d33051474bc26b01f60a9a747c3210d5d3a1634a8de69cff182c6f34dad8c1e36b273bc4c91cee00126e9c5f51ba5399e04081509cc713f44104e578a2a0e72727c5cb19d9391e3a48a82960f0ccc58382a69c83063c10a4e118bbe0852706c1ef176d38261e986110b6137ee0ca82a69bdf02040ab4ded8d6a0ab26f1cef507ed32b63058cac8d93176c3644dd3815e1e826e2c03908d136de59e883294eb0c141868a749b3f35340af4ca1953632840af4d8b8a3a183c6c54d998986134c1fd4d8b81a21e82056c60d015934261a08d089b0b3a7c6db82f69af302044324d69898239025ddc6171775352618282a69a8f1aac0f58316970f14345c34d09903e20a467bca81167933be13682a6995b146c34f4c87810237ba640c34702c131ee0a6826b1ac13196278832b17fe055262fc69505a9315e058834716712ffe6be82e0966313345984a4193ae0b6c5204bfd833639525f9c67305552d8627c8b6097df169c1094beb86660c34148821097cb033400a4be1810221c25eec25712f92f6618682ff06262e5a5eac30d05fe0aa2065c0cb00292f3e5a682aa979709b432a470f8e1e113a5dfc2a9055600ec0d34bbb86ba369a5dbc3d30b612ece1358014974713e41bf8b2308cd206e19484f110362c425cfc1ed0029114626484db08a20fe25cdc039078d2e5e66e8316972700dc73d4b8f8c16146c1ac8e671bcd2e2e1368316970f02c40b04b81870a19c42bc4b7d8a921a6a5bccb07055d2d661998b5896eb067410a4b6d80720e625b4c01302892d960f38333000a35a41084b6186fe0fca5aec07b03e12d66109828d851a0c5a5aac51f06be379a5a8c6910a992cb627c8b2c968f10c42334b4383d633b259ec71b06c92ce62858160966b0d5c18b4b3183d616c2596c37f19c92ca6097850b02bd2c8e26983f2962f16e47474b15832e0782588c4f11da52c3e1c0857896171df42788d7d1da52c1e186821895ff16ac18b4afd8c0e153257bc18f03c12bce28a840895df0ccc0ce8aeb83ce084a304c6090a99128e35184a288970e8c2254ae78692393a3f0c3cd0fc108ae2bd822a95c3154c58140858ac202121ecc23f07b11cb600d872c95bf036415841a58ad2069256dc3331bf514fe0df853e95b300ac6434ab1864e2ac254dc50d15352a1e1a28a8695ab14443d04ad18a22278a438c32b10e12b3627a88209593))) (q (q (ReplayFast.packedGroup 6 0x3a64305851b08120f541e984db098a134c3d086e10b2e26cc31d8b9b1ca62e3a405c119032a202c8035011868e0a5a807c327065623d2806c15710e2402e19388f4971f2e3c0db500988162242803c119032a0102802c6630155400e334854c8593182c28d8fe51fea10241ea83d309b6131426987a106721ba429082c91366182c74cca2902f526ce37086e907760ef431d80f102f62d5474c8333040e26ca74ccfcf023202aa164c6e90dc20ce47f28ff50a4205ec305851b08120f541e984db098a134c3d086a706be2d5451487c907360b24801863b1ff21e442f88333171e3a62801c5911dea11a408b8ff10289400604e8014969709ac5a54ff38be20054338811708dd3fc61ac8b511bcd313e2b88c4e9b8b02ac08c8dc4854b37441524fdb8ce20aa27cfc6690db90a9623482a508cd378e08b801497370f1c1bf83850be11b5621a868f092d1a6e6f1863a8673182c7f2851b06723fcc3d043398672182c7f28a291fe10ce63058fe51fea148419c80630b2e03c431d8b6d17e90ce6290860b1fca3fd4374833916aa05ea19cc60b0dd21b8428d840909b60f4c1ea839b1d461a6c1df863b00be1a9c36a83391ff205ec3e482c91c4a0ab234dc0f102f60d7c5aa87c905923aec5cd869b0c923e7c1564b9b84d21a447ed854d066616445cd80aa9fff031c0bd4ffd9ada2ac27fdc597078e06dc62d82eb03c13fe62b88ff90be13e7e01b80ab002a0ccc1018f9e9ff30ccc102819b13493fde2b7839096db15bc5b64ff59fca3fce0638ff18a421ba40bd4fef87c627e24d9cce30daa12244d94ed59b56057a14bc5071daa057a146c2970519338e353826919c5218620b840b10c13fb61998039007a2de27f5c977093625b27f4c1d309660f1a7f3c63b07ee165c77a448d80160e7424682789fcb1ba47eac52103013f3e1da83bb08de18ec33885f090bb3f3c42e49b39faa379a4d2cbb3062d224e3bc85248f5b1eb41cd88779e12224a3d6c5210f5921a606d80df1875217643b886910ba269243bc9e11366091c43b4fe38cc6282c745856d0ace18ea7f0c41113852176118823510b921be784886e94b7139427184e114b53f7e11d88fc9fbb25dc24e89549fb70aac3248bf29c3b058c5f2826b1c393d6e2cb860297e73d6c5f94fd9847e09444634fcf9fa63f3c41d4fd78b2e38127eaca6d0d353f4e11f824b11bd3f4645188910f0e21d24a6c417082225327e7c23304722162434c23b046221a26c2c82b1a9e079c1aa8d849f9b102426e8431171507d608981f51efd3f2e27d8e1f0d0d35de5738d77162d3f266bb86b09f8f15d433a427585da0bbc13a4fc5801e019a7e1c65104e919ee2b6867a9f0b0d547c2413382661d6a7e0c51515693efe09f8a7e9f7b0c843584fbb886a137240ac5a70c311dde19b8814857f099419d8f7d0eee0afa7d7c1911f5d3ee619b83169f6f164c2a64fb58ae217a27d9c59518ad3ec62e885e316a13dee1958f7a9f5f02841084fad8ca610dc13a4fab85b23df27d4c3370bce295c10d4f83869e0cbc7c14db7868236da7d3c4390ca90af613282bc9f4b20cc3674fa3993a036c6214fa198e6038462142bd85b20af27cfc6a904e60c5a0a4c0130022029209bcd4f10563612099c149026e00240994f9d9ada3dfa7cdcf7f1afa13a27ccc5df0c8120ce19588328cb319643ed4833905e20cc59ec74d16793e5e1a882f306dd3e560c880a104293e4e01680a49f23176c2304f8f8b2e19027c6c1d50c7d3a161ac8e849f170d34176836e9e9f13f42ed88209abf13f42ed83cd1e9d334e372833106dd1d361958d5e8e8f020466941f58e921d343c1874703e91c1e085810f0e0d3e2637480ac9f0f09bc18b4f859a9e20ac650830d1b093e0e0f38d7b105e1d5c6c24f818c3e1ac27bfc32309d6044c0aa4f7d86760d926bdc32b09e235b46a88d7a9b0b0d2c6c24f7b9e1a35f458b4b2986862ca26bdc8711af61ac27bccd6d02a9357e6b68d511abe3dde14382e09eeb159c33a4f73869e0dba359c4f106561acc4384a57842e084c01b8a56985b06fc0de8c2c8cc700dc01a82a68cbf1b84056453d8cc614f432f4daf86b636ba0bfc17f1d393dc619a8bbf05c93dbe7128cee94130cd4336803b855600ec154417f82fe28227b6c6e51b392a061a28a810e913d26286834b02bd37ee19a866f09f60b9217bc34b05ed05fe7a4834f02fe1bbc19a8dfb06dd3dae01983f69ed333bc01882a69ebb183c3d04f458a3e0344799c3cd0c2e1022520ca41128526b62b58567055905fe0bf89ad1bf70bbc6fd4f218a961a6a6d1c37f1b453b6e2e1881a9d3715b42f541a183420ab20bfc17f11de092c4a14db79b6e1b3a71bc1ed1d3536c62608db0961f1dfc5874d739d3e0d2c2868d729bf705fc477824711a933be1538f5b034d2e7e3558eda971718542a649d7827200524d6c0d5030226b47a282471e9206b44eb4b0f9dda00524d6c9ad14132e2c7a249d985560c5c08b8b9e93ab034453f8eed1dfd26b67a4860f1e8a091c4ea832d1e920d3c1b786e9135a002c06a817901a20d3c196822f1dda0c3418a8bd5055600ec46a8197002a2e5c07d80ff02da3c8432a49d59e8a260432b8bfe935b0cb47a4834f02fe035404089ad1c2e275467789d90cae282c73d8617045d27664ec824f141126b606a817f0152) (ReplayFast.packedGroup 6 0xe1437c4b31899e136420443858c6a36c431b8385166240525f9c0e501c6301a5ecced50a492ede2b78c5b07323ac47fa4889876222225cdca6d15f92db6579839c94b70fc45b649d59b2e0e7409e89af802a224e1ea8af290d30c341368bb68f633c24421407d90d21ec40728c14808301f431a8521008232cc43bc60f204d21be7f683928d1715340f58d78854b1be478e8ea280fb01f43458041054a397403647b190d232523d7c409098a0f4c80a47ab93ae370a345c0410a3a148416486f900fa0e1620483d30bba131480a42a580fa14743d080410666052c16485210812131426c83d307aa0a94377835106da0e1475183bb0c763fe472f826d0cd20aa21c2c521059201f4020851d0f42102426284d907a60f54152835106da0ccc0a58dc31cba1bbc1c2868b0c6e3fe41e38e97070e00521c2cffb03650a9637c85dd2029010603e8041070a14847ea83511b86122c25b404180fa0e14020860f00d9010629082c900fa147402083850f561be41a8836d065a1e84152438f9b5a0c545ec42a58a3a370c20484d3098a0f541528e97002a0464234846b071e19a47af47ab9bf619bc27d85db0c66102426987af08d50e16020807d0a420e12235c4d3098a11aa1c2c51d03021bbc1a8836d070a1ec4303860f0c6a370c3d58b1503651ec63d0840909a613141e983d507760ed47e7863b02323fca1c2c51d06a2370c377838508121a2c1e9863717350e1631a860f0c0e0f1c1c287ab8f5619a457e47ab8a9a121c6a1468b8a3a18ec2048591076e134c26283d32006119a020cccd00fa0104319851d08120f4c3d086371faa0cb43778eb10be215c458a848d0551192e449883085bf26bc29241f19c421f2a05bc5051cb1021e18282fb055101b60db882307390106666851d02b2052c03e82c90c3609dc29080870372010431a860f0c0e078458a819503e20d8419686ef06a2370c71281b7056609a441182ab17e612cc7f586a90c9629b44eb8dc100da0f5480c84dd073a13fc1cf83d7016e1084637868b1a3d02de3d587b11e26379416f8c8f1856010c05b41f18df219b480a84c30a9a37e42438bca80833334043851d029601f416485210f42102431d84d3098a0f4c1ea85970b263f5c2a690150df2296c19683511b8629b47518f5b03e2408c5e5839d0cae27540e88041021221bc43b900f02aa35b43a987cd105214941708c0b8a0a263a437d0092032012c6378d1f03fe21d2043c7fd010d0ac680c8d03106d021e666851d00fa1e84204863b098a0f4c76586ef06a202a4158859f010e15ac437894d18510ac628e87a1015218ec6e18ecd1dea0e7c1cd8feb203220dc15881c5188e30d46058adf18290ac66478cfb18d20ac46824ecb8592148480a86f89c3b13f480a4d4384da1b7207fc0ff02392ff6199821317fa085a03ec40700f91e2e1a084a2891b09a40da407d8a4201f40bc419b97663d42052c01104d6045c677407d80fa33342468f1b0f16078203ec48d0c6e029403e416984d206da052c3cd1e8e0e2c0b4407d8a420b2424686371bf61be419680cd199a01f40528215033605a2052c0a50336350c331407d8a420b2424686371bf61be419680d1199a40a42cb859300fa06da3c5c19502d33d4c70e407d8a3a058c0b480d1029609a416a807d03a20e7415482a7085e1a4c765878aa053034442788f3048e08d4463502588662d2a7cfc26d1f3d407e1d58d0a9e531aac2f84b3582962cd2557c327155d3c762ee8dfa97eb3ca40e281c916f512362468bf50a423f5481286ef06ce0db40bc87a9066603440668163203e1ea42ef83330d36167c7f18bb31e394096670848d1faa1bbc1b68bf501a203341999023204a409e57b81b2a04b18dc10a819d1c82167a811cfe30149408601c8396a03b14142924fe1863e055a43bc94d10ed3f462b885f09e131274424488b8b660012437cfd110de3c24413888b0a522ac2614c04b185226c4638c1fb03f231c2745c9ad1d1530a60dd81bd185121864308fe110bd3f966e883911c1e15cc1564d039a0607140e38c449a0730ac0e48d02891b33345fa852100c206040bc832d0dde0d9c06881631fca123480e85cb8b962d745368f04a03b407c31d448da03a058c06884ff091a407e2c98d97036d12360b180d10c7607840db819704d20b542f886ab0919365e13482d503a2365c154501d9fc639ea80cd0191876038463740878a4212e431d8e05201233fc61d8d0b18de347c0e28086a013148425c901920113ac62b68eb10be1406e2b3856b0551406607280e3181540268048888a02f15a41cb4bf5859214847f2859717ea063c31d81e10bba0bbc37c4ff5807a0ab274cc96f093625e25facfe50b2e18ec2d980050a423a641968bf50b963c147f48a6d044a2d727f4c34d069e06da5fac2ef03c2316c5fa4e998a420b247f285970c761004202839b1d321be47fa8bf49d3316cc002819503c20bbc7f486f9007a0cd435d86b51d320aba7f6c03f1fd9405619a866d05c9021e1f18086936b14144da4e8b834e3a2a809c4fd07e51e2e3c5854c9d3309ac74c4ff58baa176c1cc4fe58a4205e478dc0d103652f763c58bdc9d330c441368f1a9d1733bc74582ac971f0b2429086f8936706f4362433986960d0c49c42c98a42182c374833905923fd47f289b300c63a624d9c60b0dd2)) (q (ReplayFast.packedGroup 6 0x3982623cb95188b0e945d8456b8ad629da22cc4590ce530d61d58ea0985f1a9435385350de9309635486a70d31117622e867297bb125c1ce4bb7976e2e441d18bac976f0e9c1d68b8c97371aac35485770a9928462ac844107ba0dd23a0c74114222fc2213c62f17790ae61ee855b0572109a3fec3310ff92e3e0fd818896f33cb41304b4b881e16e403b455f8882157c33047ff8ffe11ba59ac5f709452bfe19485bb00ed2b6e6b68d510ef21e5e3cb82e095470f346ed4a7585060a1465747f587c600943fa86de94c739340c549d5851232920c6c02b031926be24d8a12935b0b6c46b464b8a0a192c72c499f89a61314233488f933e221c205888e933f105c2088a46810f0cb4043836e933725ac4be849f12a5224e44981c5037a3342449cc25037630ba16fc3450a0a0b7a43bc4f908cd21ce20a841b110921a61978d2c901713d475b85368ffb1bc434347c589e612ac6a947bd8666063c5bc47af8f2217a43558ddc8d7709b45c58a748d37176c37084608cd70cc437786c88cd3173c67645cb8bc219ac1724501864605521c7c34913690e162778f36854b0d6c6d34085804e0212067c0cf1c6d09ce1398fa6840f18547064195862600142d98301042d01de27287bc808301042908195070a081c04d809500ee03ac0bd83570f5501de0208521032a081c0758385008214840ca8207013e01dc164817b054a3b4437c82f51e3a3fec0364387870e409400a438580820e140638077071e0d5c1628dc2871f14840ca82c90df201041c280c70a3a0e3c31a86370f5d0e3e0ca852105921be419a8041070a031c10385010c661ad42ea89af006a00dc157830504da0e3c0db45018e4e06da26fc31f191d0e16290817b032b0db403bc077032a18d443b4195808201dc0ca852105921bbc1c280eb040d06561648521032a1be2103cfff01e106560208077032a081c31b84df01d6390226fc0410f8a0652103c195008201dc57b87c4832b010403b8333166203c472e8367013602540ca863b040e21a434584df0b2e2b6c33489d5036d137e03b8e5d0365081e2b38872832b0ccc2d98207000a269203bc1950dde01042908fff032a1bbc19a86a500ee183c020852101e205ec6e08b35036d065603b840703290a4e19e8aa2832b01dc02080f1052618d40f08195162a0b2429086f90c1e370419683671e2a2e6a0f8c50503e2148a149c7fd00ed05764ac849d12f501de03b80410a4205740bd851d018e03c420489af07a619b450541698a3a031c3d0415d971e01de0ae85b3000a18dc020807701921bbc19683670b9606cc0b48b151e51066e61a83a3188905a62d98005036606dc58a826915fe17c20aec04100ee05740b480eb1fcd05a6020815d00ee101419680eb0c761a6c005882107ee164c26184c709f2137c434807f054d0576020863b00ee02bc0b786ef059205742c88869065a23cc45f898d05ee1d5c6b68a8b1562298a0aec0410c7601dc1ce84050802030c057816f0dde0cb40b482c90a4203ac005819b0b2621a414981951ba2005421b815d09fe2f7413c415d886e045c5a5846d024e195c4c6815d133e0b84413852908ab22ac558899a82bb1414273815d156a1d5c3a48a8b201a23d40488a6285270aa41538003052613fc7b04293a00e378a0cdc4e70b3e26b408488bf131a0bdc8078d4480ef05a402080f108aa18dc03b83cd07e22bcc1e3839c80ef11542d980050c6e01041b380f1166238546d886ef065a05a40cd83c7176e01dc6e2419b966238546d88d55073a0a4c5798fe303351156020836701e22cc470a8db10dde0cb40b4863b08aa165c2c988690cc614041cb8ce5200a224c1ce4501808203c4196863b02d21bbc6d88e1516620d9c22a859310d2198c2cb8501072a0a4a280c04101e20cb431d81690dde36c470a8b3106ce11542c988690b2e02041e687a115e614047ee84e70a461f346b681571516402a22ac63b1dea33941498fe301563a2c229c01302390a4e23384691b8a0a540a78c8082d30104164852102d2202c2d98005188e1aec31b81e1032a2c542d9800501860cb43778fe91d462ecc00a8433022e03ac5a582ab0916114c1ce829308aa36843558fce8d771be47308ea30d7609e42188eea988f01043e2816890170b242908c47008218ec0b480c30a420cb465985970b2612e425b842f10d23b345a580150cc6202a659c32d008218ec0b480c30a420eec751859f014a26b408c801482d3010416485211c2a03c40b4863707763ae47668ea3188e14545798b4b065a1e841ea900504da33ea4d7c17b0a3a1e84204819b87aa02aa0b4c0410c7603c45988e150592148475189af162a07840ca81690df20cd435a8eeb04da2f2c0bd82ab09122d346fc41698b6600141968367052601dc0cd801480ef01dc7768169062d26be02085211d4618ec0788db105921ee465986f9066a1ad40528f71010e282c134817b135e05147974cb38082148475180f1065a0d9c6594d05812e4002659c0a51965340e193815699f714544d78f5f0ce2282a659c1b3091a198c5874c8f9a7e055a1c2c3850bba18ea640c077062d31a62b49020933b141428385031339311e37c8dfb1d4501060208ce0985735f43c34c29951621c41868d4a982b088417b4c0981623202149c66905262bfc2a64c0781b6036406f8c08870b) (q (ReplayFast.packedGroup 6 0x104452f405994ee153c0d3856b020e067c0e88059172a007c1ee837901ca18b46744059834e041c0cf81d100b21e743d187290392200a02cc19f034e18a42b5810703a2072469f819f020e03940e481a70c5229dc2a78059036608740da81d1090a0b1c5d2857d058210940f981a2834f069c35486ab05362fb42a6857517e2041c5cc801f0ad62f6c0cf81d100b206cc22b821d04562be4072862f008601543918e950eda1fac12f8ae106c200043f68d448537069c2b58bdb020e067c02c8315061617d431181b3045618ec11780e50192218a0d3c5390d52069a115c56b020e14e435481c917b6069e5178e5f0cf9041e2b58107053608ac0d38a9c8457069c1158acf00b227ca115c53d0a82107c0d38bcd0d521aac5f6854d0aea2fc42208465033e14e41ef862f045514f629e8541834e2e6229ec1d10af6067c31185550b0a1f946c987b500b2069c3a0446580b2131c26a8f3d0352119a20fc03100b2060a14dc1071a85069e2b88a76820f074402c8107034e00c414d8b9500ca03b457a80ef15be2b2a14dc03100b20a6c5ce81830d521aac2a6857517222e840cf86290aa2074402c81b3036a115c10e82b315d2037c23284851dca2cac5d2857d0c8a11dc20f4465833e18a40e8805916de071c16081fd13e62afa14dc03100b2060c53b857503a2016414d8bfb08ae2bec56f89f315ad0a6e53b857509aa131c233819f07ba18a42d98539053618ec2a08bd08537074402c84d9099e131c26a8457045611045788adf13e627a2115c0590366183c52c41a7820e067c29c81d100b22a645508a8d0c520f740d38cdf0fce1cdc22b8a7d01be10820d3ca990afa2aa47728bf5139d041e0cf81a7151a0f7454c857b0aa2187c2fa85b30a72074402c831506161a9418884d508ca1fd431d8a1b14f22734530803717ea1214772887d191e041c5548aa50536187432d8a2c834f067c30f85f50b6614e40e88059006216d42a8863b0a7a0f743fa8a47077a171462881a7158e15d41158ad68b8b17d418a830b0b8914f630f85f5062a0c2c29e8c510b8b08bc0d9453d8b660c541818217157e0f840fe8a02845714f450841a7806201640d381f30aa2067c0e88659157e0f841158a1f0b8919660188059034e07cc2bd8551033e07441ee85c50fe21f9466f45b5833e187c2d98b9507ba2e542fa853903a2131c26a863b148e0ef45e48a770aea2f8c23385418882296229ecd930fca08aa0d1c29b0345119610e81b2889f3ab46c08e2a833f1aac35486a50a7214f40cf8bb50ae2397c2f4419f8ad62ec4315853d0d521aac2a6819f033a15ac5d8854116e6071c2328bbd03e62e340e880590b1a1f943f58d931d2a113c58685b50afa2f040d987c7043a2cbc16087b301aa11c454845b5977a2e346c9844f161a2ec42aa84c70d4a13543468cfb175a119c220837513a626ec2da86588d1b06d418583110cee0b522a0c56b176211945de8b8d0aaa074402c81b5090a0acc1638b2f178219142be85411772115c576862b008e16143f187eb1dde3a54346847308ee0e745d683bd1522007c0e4880e8a8315f432285550b4608ac3ed87e48a7b14e429e8ac30cfa15045da467d8d561a947e8454194762e3229ec56b17622e3429c81d100b21ee401b867d176a069c13b8575177a1c3c14d8b0d088e113c2a0879f101214f42dc85bb14091c3e2b58bb100b200dc0d38575177a1ee45da8b8d0aaa14e40e886a5186a1c3c46d86a90d4e26ac6578bc093572b84322857d0fc626ac4d485b50fb126ae2db87d88e1f2ef45c684c70d4a13545d684670882272c4d585c313a515062aa844f0e1e364c2a08df2986b071c5b94a2f8d561a947da48078e3e2ba23a0c9f3159d197635486a7058e1a6230ec5550c8a16143f28d93100e32941ba865d1a5a2a7229cc05909b2131c1fa87b907e507461cf81d10a72016474441d183a215ac30e8b9b172918760e883b117362e322e2c5a30c3a171a29cc1d117362a320e8c1d107460eac1cf80591d122a420e8c0590ad6311466c8a98833306d4792839c80b3073c0e880591736066429c8c45153114e61d58cb283332a345ca83b1171901665cd80590b8a29dc2b8819303321d0429c47b3808a30d23a0c0d509b2131c07080db07e62b0c0538aec8a7329dc2b880590b8a07340e881b917622dcc5da862b145d016602c84658aea29da02cc5c503a214e43a08b9b00b1109631485890fca1fac6c98e950f3a2c2459580e50e59016653b854f037203943168425084201641ee8e9508ca2e52212c4250f651e7600f8cea8e83352c29c85c5039a06e453b857116fe1d04072879c9a9707446a1c6ab0d52352a29cc5c5039a074435586a9173614e46a18d4b9a962f6a6a1c1b903a207342e28b9b0a72350c35586a901ca35146a5c5710a9935165178b7e9a8718bc0e886a917b6189c2b88b1d17bd14e631681b90a7234fe5b78b9501ca28be2c6879d8fd63a540e545398a72007c1ee83790f3a1cdc07284208b8b07440e781b90d56136435484c715322e6c2a68a8d0a9e15c42ba8193032e2a74552862b0b1a1f943f88d9315220fcc1ee83751a7e171432d8a2e9a7f1a944b2865b0b6e279a696c5b50fb533ee35486a7195d33463f2858c99670e8c5484caf89121a5a652c55507563b8a647c6a90d4a0a747e34c8186da) (ReplayFast.packedGroup 6 0x7f455b80290392091c54280ef110900a602c86a50b121f4c3f280291b262c041ba829f087a17ca115c62b0ab600ac0fd8cd6800301643528bb516b62f6c317802b0ac606fc1d183fd00021efc3f28d931b9208ac0c5843d04ee17ca000c57d0cba00021fec05905771aac35485790a9907060138a54824b001c02c86ab062a13643548303098e0754700865d0a9a16843328e910ad218d410983f3038206cc0da82b305760ff42238bed16b62fc40008b370afe067c5e684770249111e02c844700960f74524444783f6269c4fc81bd07ba0f8c5488e9315850ff602c8b4917320fee0fd89fe8577131c26c83f300b20fec5c68b49173207ec1fe8e9305760f8455f43fd80b22d245c684d9099e2a340de80e51cfa21621fdc4c709b20fcc35486ab0a9a153c32e83fb176a2ef45e086451772016402585a30afe1f643f7875b0dbe187456181bd1d262a421fdc3a507420fec7808a9c87f70f7415d819f15290aee02c8e93140a07ec10cc1fd156d070600381d50b4218d4598412580561d0a013c02b1b263724115865b0315001e02c8b6b000e009c0df8be8804f001c10c8b21037201645b58303098e0c4426a8e9118020abc1448a27175211bc2238a32800f1aac3548007004e0aec5f44027800e0704602805916d6155c2be81251642009c6e487e5178a18bc2c34125800e04945eb84d9098e20b422d856f1c1e0fe41fd8bc507621cfc55643fb80b22dac2ab8007024a2f5c0e08c0509b2131c1fd8027164220b422d856f1c1e0fe439f8aad023e00741fe43fb9b921f945708c0100e315cc53b402780b22dac01386a90d4a062c04282771cf23002003c3fb155a001c02c8b6b175204945eb8bc501ca113c5f48ecd1682011436281fb17f204945eb80710aca0a02227c3fb155a2f14072800700b22dac5d4802b024a2f5c0e08c050afa18bc3df87eb073a3a542458055008a2d021fdc00717522f1402c8b6b00b61cfc56e40079752001c5f483a31789001e5d48007155a0e945e24007975201c402c8b6b0606131c18884d503be3c447488b21055e30042378006824b070426784d509322f741fd8ba9024a0e845e24125838230141fd812517d21aac354854d1752126426384d50ace3004212c46703ff1104526412580b22dac5d48563005601c435486a50afa0e9c22781251c56300459087e5053e03ec6c984d7045600d421e867b03fd0fee24c81c1099e13545ee81c1180a289c5f4805916d6155c1fd8b030fca37242128aad003a37f453b856f143d109608d807087f7289c1fd42bb8ad215320e0c65d00e3070403889bd00b207840da41c1971201645b589bd155a070415d8bd708ba30143bd8c01050a19142128ba9144f15a453b477b8ace29da22ec07118490aee03882bb184a301215dcb8914ea01c402c8303062211741548a2705763a1c5a04071937a2ab40388be914ee01645b58b89003a0704159877b180215cc5d486bf87562552038ca77171201645b589bd155a070400e830b0622159c2b48c01175201c43b18dcf158a2f5c35f8e8705a926f65c489bd1485117602c86a906061a94188845c94eb01645b586a90d4a09dc1428f75180111762b3845d1ee9290e53a8de914ea2fa46028b8906160c447438b4105aa0aec0db8bc50c5e234c5214a7597ae25541fd8b89137b29dc02c8b6b03760c0c18881d70ace406c7888a7513790fee5f483ad178908660dc805916d606f47888aac83ff2ea45fc805916d60c5426c8303098e2b7410c83fb03fe3fba586c42f0956119a57dc217042601d46dc4af186aa09a46ab8c7b029e0654331801495db0c3417f82a695d315c458e4adf86c6002a56cc01102852b1e5638ad918de0f746364ad987c20f8c6854ac79a3e31d41ef8d148f27139c53d879314c52aa6062835b1b4929f61ad8cf494c70c7c2b04a3f869a28fa530c50515cd297e20d8a5986922cd2523c35319a5196628286588d871b943614a3f85d232d251dc36d03c128be02c8b53169211045b14a1f83f62fe238ac7150d61286e02c81fb009526ae18a89aa9423016410849e9818a208a4e9c1db06dd117622e82a68a5f0cb429749cf868a128a4e6c555005606fc3e949cb9f923a7a4ddc09f1b7526ae02c8212911f3b3c7624873864e07f40ab486380b20c541818212900703140c047fd911e103c43947b586ba1ed23fac79306c91fc61648cac8fdb3ff43e645b585d216d23f1cd4906dd124e19b85dd09251f6e27d86ef0bba3a9a3dac60d045d1ece2ee8aea8f3b1bbc3c2452f85d214ba387c32d0e1d1d066b781548e1f09a417482aa8d1b0d240f8467d8f9a3544274465988221492314c55d171d187e28785368c3b07ec1be45c58a2e13722dac32d1c2d1616283834317b115d66158ab08ad710fc25f456186820d922afc32b1ada354475788708aa30f7c1ee88648a83195c0848c648a7b020443245398cae16cc04086b289230ec42aa801f06f2391420f44858afa0e9c2aa8d8685870b0c51f44658b4e16ac1174457892202a400981f3023a10f456c44258ac200ac531855e883f010c06e83b100a90b062ab858885370ca42dd84e50d61024e0fc802307c21b6c718809280b70f7c02d425f8c7608544fe422b80560dea0e8c4f70ff9069e01f80591e2a31fa02ccb9b00b1068e1958d7104b5067e29a8c80820f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa141418be3162600bc03380ed01de2bd45658bb1012629dc2b68bda805301645ab8b7b03760c0c1888a9903c200a41548be3050a26e4623805916ae009c4d181fb03f20142014c05903c22a645ab8b7b03762ec4072802910be13642678a77036615b473e8bdb0c5a271a014c3af074a2f240148b94814f000c2b982a70ce901465658d5517b5013602c81bf03922a12014c6a90d4a15cc22c4001800200a4019822a80530004092800700b200a4026808500a22d5c0fd8bda810b016454281fb153901460038125000200a402680550c5e014402c81c9076203940538b5b03ee021444380eb0762271c02c8b5b003a155c16b80070d561a9c5988af90c32107c1b681ad0e423a545228a3d1b921fac58182bf031502161ce84cf09aa021431d40a780aa03941d881c90c5e0154352858d0fce1cdc21085c314a9015650d8bb4809b00a402c8055014e012c5da8a91037e155c00e862b009a37f2053c055004e00a41ce811b036e029c0d9411b8c5e1c9c50640a7899e135416382c505da398429a8496810b183c0db819f058e0b1424b405580a200a402c8b5717622f6c54c862d0aba03940de801d03121d7c3b1876d0e6e3a54130836100aa0f5c21185211cc1015601c80270726015457a80eb014d015602c8b57003a06f4072804300aa0ebc1ce8bc909563982028c029004e136426383f901d201445d88bdb15322b2c31683e101ca280c43682a10c75014601480e9004e01640288085023629e2042c62f07620394042411b8c5e03a426384d907f201640718085076227c454e40e980b203a410c8b5a81d307ec0fc8ace810b097c150886a80a301640258bb5158615740df862b144a01366e487e5088e15f42c34029804e1aac35486a50ade17ac78285f0804f016418a8303042235544d54001824a01643548001004e2d5c5d88b95005207cc0268a99074a03940de86c50086011457a8b33080e0b140db8bdf1cbe03243138886809b0c5418180590e7e0842014c125004e2e545d8800703fa04940138001000e01340cf805916ae06f454c81b91e222c4c5ca83150616131c26a8bc908d2110c4fd824903f208c40148acb142e18cc042822e809b04940138b9500b22d5c2b1802b0002001c35586a9098e1a9426a819f179201342f883d715921e8c389818b04ee19d42128be2809b04945e484c709aa15b43c881ff17c500a65e486ab098e1a9426a85eb1d361e445f184411495009e000800700b21aac352802700962e342b181bf00522ee42bd8625009a014470589cd0fca0f5c2f8856d03822ef2028c059009606fc0148bb90c4a15ec5c683ab152201445128ac3005a019c0748b3080a3016402585630e95013602c804b037e2e340158315060607cc1088dfd1b921f9470583ab06ea2a42014cb8d00b2012c35586a50c6600a454883ab009a07cc2f78e9b07ae2ef45648d930fca0142026c3ab0c660164025802b0d561a940268dfd07ae37242f487e50ada2ef4028cae1088d00a608d8059062a136418184c70d4a048a013c001000e016418a84d90606131c3528029004e0144319811b02470fd4321411b899e1354016839d03a6308408d8183092d0216016837680a30e8c02c805116be06fc1ba808480a318bc02c8051024606e47888c2116022d9c242819f16a5048e2bd83a30c5e131c26a8123033e28bc23381d31389048e02c86a90d4a15b43398675087a0a7c3e18b0080a315ec1d1862f0d561a940df805b139a0b041eb87e51b920df40f985f10ada014462c8b3080a315540914027800e000401483a30aaa18bc02c86ab062a136418184c70d4a009c1fa82110be217bc2b6863300a20724042857b1c16112c3f28ab70247048c56b408580b22d7c02d8ad280a302145504027800e000401483a30aaa18bc02c86a90d4a014454281bf010a2a84319872514a22a940138cd0810b016454281bf0aaa1aac352857b1c1627343f283d71b920df40f985f10ada07045524051800e000401483a30aaa18bc02c801f01ca072402880850c662d7c70587e50fd6364c74a8a771dc601542b68a2f008a3a1c59240858746221c07583a30d4a294402c8ae30aa21242028c1c901ca001c1d1862f0b660b5c35586a50d4e02144e3888714a2294c0288619035a28f41b6834503462912028c4d9099e0142042c0e503920e8c31988670109048e35281c0810b136435484cf14ee3c14204856d17f6048c38f8b18805301645a4802903f22afc04283751519021602c8b49037e18bc0728a770ada2e8402c8b49003a0ec42c687e50fce1fac6e487371d2a0214210841f16120f5c403402980b22d240df862f00522a341d8801d13b637f2014c315060601640148375042100a602c8b49037e18bc15d8a8d0052074c4d342bb80b22d241d8801d13fa37f43198dc9173a1f942bd82c0800304940038059062a0c0c109800116922e640fd89ff172a00a60cf8bb68003049402c82bb024a000426384d907e6016418a830304260f8c014857d07fa111c1ee89f903f619745b344478cba2f021fec3a3176e33ec5e043e3800e016418a8303042604945ab8bb103f60f744fc81fd8742067c5e44029898e13641f98059062a0c0c109802907460eac0258a91037e07f41f18ac306eb00b4115c1d300d107f650d81d3135100a6315855b00b208ac02583dd13f2) (ReplayFast.packedGroup 6 0x97a003c22b065a0c4402c82a705521aac18a84d90d52131c1a780fb000e02a4117854d0e4a3cfa07dc32d0d4a1a9c1a7836f0dea0cb41888059054e0aa435486a501f600bc08c8673203615b45fa81e1050503ee1a7832d04560c4402c82a705521aa426786a504c2045c07d81790ce605b480d856d045a18ea130c34f04560c54144817904c2032c1174289865a0c4402c82a7055219c408e428381d226c2130c6a90c1108ae1a7832d06de05d4115425f98ca23d2115c4d9099e1a943538e7d0de90866802866308a508161348af10d5201644d58725055107fe277808909bd07f60f78668814f029c36041f7886e04ec24b41d78d1e15320e1c4e714f5070627e85cb0d4a052c28e8aa308620f3420481c1163a113417241c1879a102458e8f46833f079c0cf41af83ce36940cfcd7515d208420ccc5130dd60d4c360418b863e1d0453141859ada35446d48d670d5d048e28984f70d82029c34f411b8c221532079c2c5035d035e102820b062d02e65608c4f07ed029e7098d948127010c40740859b52035c43840558a1a0152038c749103e016e438825b010216cc56640558696353c41582f70d9e02bc2fa8ad480a7146c1e98611081100ae0ed8ce6804f0cb43f1402580660ee41ce8e3d03ba0e52011c4e50a0a1c52003c03501710006003800100460094013802a807b00cc1c9402b873a0c441858e870332122416a81b70b0200ac53b803d0ade016418a84c709aa078411780c91d5611bc29a8ea2807b016418a830b0af2078411780330192019a015ca770ada009c31d8c2e804f0c441ce848906163a1c16a81b70c1e30ba012c0250002016435483030d4a0c440538001004e01641888303055228ac028802b004606e42c08f1117e900ae012800114ee15cc013805906220c0c154802b1456014401e84d5073a133c33b84968057008c000802514ee15cc02c831106060aa401580271456180c1ce847314ee15cc2b78051007a015402d87e50fd21fac6e48d8d1d2a014c59d8285164d014e252807100a60a145f88aa50db6019c0778ad680a71a940298b8480e3007477d405b8b1a109c142862b16fd015602c84730d4a2d6c5b18053094a1dcc3f5862b0b19014e32d8956805701645a98001004a009c181831114ee15cc1548053145500960138023000201640128b5316ee2e440e18a7700561f946588bac805701645a9802b16ee070c2ab8dc906fa062c029856d03f62f32012c0270046000402c80550fee01645a281c7169229dc2c687e51b26016c00b801f004a2a1439e8ab680b701645a4854f06f628bc2b68b5b19d6012a02ac0270046000400386ab0d4e01545b781bf00e2016c042861b0c4a18645c1408596de024c0798b83010a14fc55d40f396de016418a84d90606131c3198b7316fe084c1f981fb07ba27e2042c1bf0109024e0df86ab0d4e186450c8b83044215ec29f8ae518b22aea02dc1bf16e618bc02d8abb010a101c3078ae501be03bc443408597062cc42bd8c5880e3160402c84d9099e2a240f081b316e618bc07289c71cfa217a02ac02700461604000805903863b2401181c314ee153c0138001000e016418a83030d4a1a9c02a8071005602140c587631b92373c3f283790b1a0f5c30d84270ada084c4ff86f70dea03a40ba80a8810b008c0e18027000229dc2c0805500e20e74003805904ee02142bc84270b1a293c3f286331b922fec5988c770af6316456b40858056070c239854f0d4a1a9c2f9843d06f61e7c6c98d8d0fca12842c685210c361bd2038c059062a0c0c5d0856d012607ec10988e680ab016418183110cae0a141548914804f008c5db8001004601c432b805906220c0c154805516a6014c53b856f179a009c0fd89ec80ab0eb4038865700b20c4418182a914ee15bc02a804b010a009c4f640938ae615b45cc407180e20eb453b8bbd0ae62eda038cbd300e22eda042c053075a0612029cb77050a2f4a014c02900a6279c2dc89ea80a7170c2dd8a2c805328c44f785bd1469008e0118001000e0164355831509b21aa418184c70d4a00a40498f7501e630bc31b82131f6e046c029808500a23afc1f98123009606165b982851779048e09189c9074a04965b782851741048e02c8b4916b60e941ee89c2810b016418a8303042626e44d18055074a02140fd8ef51691021677a8b9880a7046c02c8a89150a02140298aa48237016408d8a8903762a1208dc059037a07145a240f38d4a1aa4003800101263dd402c831509b20c0c26386a709aa29dc2b4856508ce084c07985930dee1bd40ba83f3023e02a402880e911c103ce35286a901263dd453b85690aca168431a84d90c3606cc5b680c901e6131c26c83f300b22d145428b5300962d245ad81c501ca0ebc430801f057103ce079812302362a945d083a51779048e5bb8b6f07522a2208dc1bb050a2322079c059062a0c0c10983fb11262f345bf8b99119e2fc2049c3030622406c53b405180b201445a28b63050e2c02028cb1b050a0a2458240298046136426781d7036601ac73e85a08047000402c8303062200a40288023054e1cfc02c8b57062a0c0c565821103f22382011c051005201645ab8b7b037600bc02c8b57062a136403380ed01de2bd46e38acb00de005401181f901e603ec0c28b330eb6011c3804051805201645ab8b7b0376)) (q (ReplayFast.packedGroup 6 0x11ea091c35d0245180e6b68be08af30dfc2bc86571746267c2d9853d1c450a461a0832103160a4414f45ff86fe2d8470f85e1168e2c722f5c3211e3d17a62dc825a8b970cb472545c98a3639fa2d8c1930b260782065c0cb02d9168e74088d886d3353c41583688b1315742c0cd91061515f627686588af70cac03b457989f231941708109104e3c3c402456792420b644a3456389ee0b922aec4e30cb1029e1a9833109fa029a2adc41b1dbd155e0e78e888aab1934343455198ee07e45bc453f818e0602279c4fd1f210b26164889689a30c24268869e87573b144478d290756310a26cc5b90345135e1b08fd489ab13cc2588536899f106c57f44c786b60dda252c19315d5128631f85a70c81124616782cb062d01be023806f1019121613b87a682d71ad40b5446784de3aa222ec1dd0739109e26684cb1c46399c6d142e388622a8a102c5670aca11820d7c14d1c920652028c35503ce01446d2820508ba17d422d81ad035e065418b832f05c605c421388dd11b6233446488d508870d042828fa4884f2eec171c35503ce117402881af032a0c5c19781ad119a116c0d6825911b6394c1aa8da508ba17d4181833f0566353474f8ca1106220cc3a4878d0eb221c46d48a6305ee01bc07a802105c6011c40e4303835a237212cc1ad115106be1aa8da50c1e027c040845b035a06ba0e5c40f0f1506be46d886511ae16e446841258b722192028c8630d560d54354854d0aca0c0c0d7805101de2fd2028c35506061aa40d78da510c61c942d9820508b606b4092805082a3275c53f40518102133c0e58051089e05b44328990824b0c0c1aa86a9035e020443186ab1b4a15342b785650e4a16cc353820508ba17d422d81ad024a072c18d80510212113c16a867f02a221944ee4151867e1434368882f1ada05420e5c865137d049635381f3043a04944e089bf1f0626da092c05901aa049407782590ed61dbc6e48e9506fa109c220844300960e8c0e5445d86aa0bf413782711c9206ba22dc35503ce1a9419b845b1c9205347c3445b866e1a941aa81e7032a37c40d74205866608120d4c5e70352086a223c355161d035e02c80d6824b0494223445982963b1a22bc0590bfd08662798218823b1b8408e41f78a3207da229c32f1ee5045e1ae8116889f00d433b444d89fa172a0c6c5630319112e2e98b42888f01645a4444380b22a12220c05916ad109e02c8b44884b01645b541f5864e07d2210cff710dd107e57e868a857b0c6c15e428d80b20a321fec3591e710fee0ee83f3829e05346828015071638e21f1c33106a6029a1f0c2710ca90f7620b841b138d029e37280a70d8506a60d48214872b14547ae43938dc21b22130c39b04c10dee3fa852282471b8c0914379813e38421bbc6a51f710dd6075821086d32a7c17b436389de137a18ac3370f650c3e020817e86170c8c3fc4307863e13bc0aa42c1905602da15fc40716a90a4632b82908573144c15c42bb8a263ad215cc6e713c50a7e6ae8364852b13f434d414189560502148c1090f890a2628286ce85070e6c21d42618002077212fc50706522d2a10fc82b0f06087c367422b865216ec20a8076843312c475e405b9ada354402d414189e6187a08ec5c9023a1a7c26084cd1b2a0bfc2d8411d85f60c1c6ca84c50b61045e3068de681d3301c5f98c1301c2314a003c32d01d2001c187819506c60a9a003c007069e079c6b0811d02820d3c19680e9023a083415681e714da15b408b8f3b01a203ac6704117823a03a41a7832d06de045c10c820d1bd908661a780071aae358444681b4822f04741a780071ac2079c08b81418ea2067401b86ba822f04741a781e7065a001c08b80990142269208bc0e9023a0834156856d0cae16cc0a08081069e001c6b08d5703ce0cb45368c7b06de17a42d38465091a21f40758f0b00722bdc6ac8673022e05fc0b985330dd63bc435988c1030f24dc4c78f1714d1045e0c381730a661bac77886b3114e220408b8856830f1acc44e4141823a02041a781e7065a29b40038c7b06de1bbc3798aef0c1205fc72e887d01d602845058bfd113a195c2d986b2823b001c6ab81e71ad606d208bcf17113103a60f38007065a0d3c0748beb032a0c5a074c34f03ce03a43a8832d000e0a441b1831681d300d4003834f18f6079c43e832d0b66169c0028a6d01d215bc2a640e9800e16cc0028d57036a045c0f3834f065a03a42f2871f0aca153c00385b3000a358414a8d5714da083401a8c7b03e60dbc13b8361043a06e457b80ef00ce04741cf821902e614cc3758b0d0d32050405e818708ae1d7c6e4876d0fca096412f822b1916037c67c422b960608ac689425f9a1e037c649422b99462c0c65b421981d215941a78af701de00d403380070b6600146ab8c7b02f20da453f411783ce0d3c19680e90bca15942f180070b6600146ab803518f621f41b786330a6a04740da8af701de3e4c0bc80790dea147c05f40fb81f6045c0e381c51845045e07d8ccf0392307a07dc1bb185903a61a780070b6600146b080350d75001e19683110d4a1aa402c82a9000e26ac2b68673065a0c4402c82a7069e0c5400382110cc60aa44d5856d0d52045c58e887c800f1aac354854d0d560c44196805905521a941a7836f000e1bcc74d82a70212195c26c84c70ae619c41f9821901d2) (ReplayFast.packedGroup 6 0x39406f8c188d2b003c071c81d01c626c2349c39b00d50a1614289d4851f16cc147400f9faa003c0f3832f0a4205e44d38a7f0d2604ec7d7886e8d270e6c0078fbf0d263b4415287fd0bea139c4c689cf12691a4e00781e70a4236bc0bc45c584aa08ec48445b18d4a13ec66544678d4e1712166c98d121629644c242bf8a2e3a12159c4350f4907de46b88c714c22372007c00f0365062641181b682cf3c9c6464017987a036c64b400f9346003c00b839b1f89005e4d1800f1faa0d9c6668163002e06dc1cd8067032200b410a85d902cd005e4d181631faa14840078367199a0cbc0db8991032200b41088215061a317c37a85e31385003e29081791346058c7ea8ccd0a42003c00b85b106ce06dc0b3c693137a0b5200bc01700c2098200bc01702f104fe2178742802f0e6c0b1806106ce0cbc00081b7027e059c4e0801682cf000434a89c70de904fe0b18367065e28ec0c881931caa270c3a58217059a1e7c00bc2bf0de9003e4d18fd5199a1484007832f00c204fc2ef88631f2a005c0c4817902ce165c57b89b7023e119a0b3c4b9065e04fc2ef886300c2005c0c48f950b62059a00bc13f002e12e42cb87990f51005e6e6813f0bbe3e5443185b100c20d9c197801702cf21bc187841f03ee047c0b3413f873606dc0308179000204fc44686f509fa179c7ca8436801f0e6c00089a3199a3f5429080610972003c0db85b1065e0624159454f8c6e270c10b42b3910227220c4c1631c521242099caed1ad5005e2d88dcb061e25cc28a84971f863cd2007c521134633347ea84730ffa06dc159899f13b6003c0bc8e55111a1bd43e2811f08ce2f92007c1b903e6005c0c8800f1476012c0ac85990a9e04cc0c449db8a4212e40708cba939b10bc0338033005e11a24e4c515092e1a4e349841e938f13ec349879f05ca0b340f58e1e938b21c448649c3861a07ac2a182d48fa7063c3e949c185aa380c18682710f3e084a143c28719fd26fe0168990937b09c420f49b9827a119a4d1c521134606da4dbce5115f526c640e8c9c932f15b44cb49ab8d52215c43149a992d6261c7cd891e934f3efc0da49a3904605e23cbc7571a9e35b46a887cb0f2d267e0b181788c4b188469286251a551886310862b1a4d265e66d821491ff063c5ea8d6a81c3148447f8243133501360268a9881b3036460c80e118a9036606d80d9181923fe481849f11fd26461cd806692e710d47d689159a8e153246ac13d1ca212421d3c3b3074e30ca464c32b1191233e2078a58919320bc56d8830914f0aac01d8e24913f130c5914573814221ba210c3910ae61082402c671100922761a0833b132d226608d885716e922561c580a107ed224e51c8f7f14cd223e51b8f7f14c9223634a82be898f079c26348878b2618ea442c7cd0fae1c6c3c8487390e62252440c435083d21fe6a7882b10fb0bdc6e98e9e88db3b9c6ac846c90ef0ffc07e487390fe3e6c453486f97ca1fea436c14d1ec521ae21a88568ff71fec04c80148ebb1d74423419d9cbe15340ce8b06820f106c08348678ace24d2430c13d0029217e121894490b30d043e58cf70fad20f616c883c90af17942e9854c8ff71fec00a482d88fe09e240ec0df01b231ca407c28d0421203649c82d9124920262748970900f095c4c440cb86b6032a402c38910ed1fee72887dc8fef08fc12b8908886f2f9421b82788feb10d432a47f386363eaa3f8c18f06291fbe448840f113d1f9624f8f228cb7196c4b647e385de3d5a3ecc50512f51f4e5768dff05591f160c78d6b042a1ad45ea4207840e387a3e1cc6f01b232523dfcfeb12e51c1e7a68ce48a8b1c1c2a2444b879a38bc7a0413588961532006c1351d0600323d9c10302891e8e0688f3a8f3f178c2e8854c8f230c843a68f1e8afb3c346c8857c8f030c8c0ab477b8b6636623b7c4dd0edb194c21d472786821c9a339c6a70a3e0b8c339476b8dd23aca3b1c35d0fe11d7e27285251b1e1e1a3adcd6d1851009e177818f004d0756307863d03aa18fa3a8c8ed049a25d2322c6450ff519862ac866110121cca3a5c6a91be11cc60c787508b8f171c3f987308e8f183c56883bb0c7d17362248aa285872b347168dba83ab16cc0028565065e114c0f385cd03aa06d42a686a905851d0656687411b751d0e000827881c7038c62a4741801e38b239ec3590e571b9c6564727867a2872392c7cd1ada3544438874704b512de24c872488d70dfc25b846a8e4b15e47ee4721864a2d2a073c22101cd1c566bd87cc8e2739c451f47018cde0cd43c08be503811b7e08081448db70404368c2cb02891b3e2ee851d0296086c27e83cd202638bc2b9841e8d8b15ec361c6210f151b062bc87b08d7702cc355cd6d1aa21aaa359c6eb1b391aae19584f11b52055c58b80f500421caa34fc4f10e92207c439825a8d371fb4559436389de0d2c1b18a811fc114fe29f88228d331d243e5881f10e23abc29244ad895a15e2345c695147d196624c86588cf70cc47e545918b221902230c4fb1c3e118233bc0811eb119d62178fc08c0b0d643488de6823b181408e467387120e2c08d864d0f4119a62848db68cbb146477f816c857f0afc3e446599db22bca326caa308662f921f1c4fb07c5190e28f80a68c3f146c053461d80aa01c2308c00107f511de23b8a9a852313c4148447b8cfe))) (q (q (ReplayFast.packedGroup 6 0x354432c88be805300a44d380028053000c4d88189081600a4110c39b12ad00a601481c78e7226320a7c39b133100a60b788bf09c6157c32c4003936200a40a78003011624340d0c4e30979000e0a78029000626c42ba887a829f00a4001800f11bd04f62ba885081f31dc469b40298006003c427823511e5000e1cd81890342062427180290006141c29287cb0e72053a001c1b709761f346a88d6d00060624014861b01aa26c4271836108e6071c09e85071562243412d8da910e20b8435083db01f21c420e3c16f0532138c0e388c113420cac1a481f1004617d43ef41c78532263446784ba834305bc45f414f931a1c7424c8674827b05bc4ca4003836e062401486e909c605bc00184990e3a263421785050a4a1f2c45f8e571569000e0d9813d09761f346a8818902de0d3401486e91362138c176800311821e1c170865711560cbc4d08001071e19fc0a781af059623543fa8d4700ba06447db81e0829f0b54186826f04e2053a001c18900521ba44c6818906d626c4014813d09c640440938003068e1adc25d87cb05da20ac3bc87cd069a1a8c74f8ca10bea088c131826f04e20be40d088871cbe39242a7863a834335b4558832b064627ba001c2ed0372186c06a83610a420cb413480410aae03bc02582a70552377c0018c6f0aa2342a09ec18902de00a409e81b281f3097421f864701f210b43b4413d932a0bb425d87cb069a1ba41b58a2119420c341378271027a053e72f8692827b12ec3e68d6d0eb500a601484e3059a0a640db4029836606240b780290e3a10bc24c852113621bd428b800109c606843698497024e04f445f8585126904f629086f50a2e126438e81a10da610bc24b82cb0312148437a86d30a2e126438e842f092e04f4176836b029e071c02e855701de3c5446a804b0bde31c447941c786d6101c078844f1c923704236849115be28ea0a7c3ff0912053c02e85571e2a0a9c15484631995053e203828501e2053c8024029805206ca0d0c2870de906361108c8c817f19c408c81a0805306240b7818906da14844d886f5031212ec3e68d510fc6000401481c708423a1c20383ff0da60d4c28b818d01de017400580bf036e0b544dc830d133d06363e68d51036e03c416a826f1c92063411b88f2838f10bc28b84e317560a1c1b586d3092e049c2039011038e06dc46a809b09ff01740784489831e3924720899711fd10861a985170912379a142c32d01e206dc6e08490838f12ec3e68d6d132608dc455418d91e21e1c4c341218b7216f447a4029831200a42d08521097234741b68cff038e2362014c0290312148425c89b109fe1bd41b08bab06da0a1c1ff8467086a046c09081930be6047c0258d21050a2482090ccff03e606e413b8421031e342c025818d0ec2379409081b6850f0afc0db40298312148425c89b10dea00042f789db0be6047c2f78d1f1a42329c1b682870051276e25c82ef1fca2eac56380eb00a606dc6df85ca936306244ed89b093bb1fb429149db8dde0cc40d98f8b036d270e290899a93630e6c4d889c293ab2ac44fa437392b20dcc4b849c39386138c16649939562264a4e4c40f1311271e3368bca9387062429085170dca0f8c1cd84b90e721c744d88d228e3b1c744aa49c1848224024dfc1070fdd17161b680fa87b3171406a83d88c4318b431048878bb2221a0eac6f303a919ce0a586728b970d342e542e38d520b8a165c2cb1b65227619f889c937b003c4bb43b987720e7222bc3b91e0d074e78a845681e7074c079429f863e0a7a4dbc6951201225e4c28897131926c6207840b12a5269e20789a38816170a4cfcdc7002926462af878e8cb3141c41787570f9a2a6c74f8f4905ee148c33f85f5024e02bc32c456f8ade19024b9cab111ed25362dc8fbc919f0da43e5482581ea01ba0c4c1891ab51d7e11f8c608b870e6c4a944bd8ebe1e1c2e184bd104915ce305839b145106264858189001e251c2b98c60911b08cc4784189818e0622440c8df049a2422437c23311e5218e11b88e48ffb08f446647e3921a17a4484475b9562237a38fc24113111a5612089608d27392410b45738d26003c2b94693801e3f4a2e2c5c5142a093c4f045c5848608d44fb43d984ae0f6412589e48ae7239411a88fc87bb145c1168e84851f0014147819483bf35440ef4351853206c20efce190eb504c627188ce81c317dc34640d9865e1f8a030cdd1154e084a007c00f109d01160e481bd19e5003e007869501a23382007c0610d26338400780451faa03841a881df01b10386007804500c20e6c2e2814b000207741ee80e081b314640b680d9027615ca030c39b02620114007806103bf101c6cf40618a4201141e680010a2a003c7ea80611bc20cbc3bb87e301c2106c4d440e18a4212e40708d22826333840228fd5001e14541a8816d02761fec05080e2808b14840bc81b30262003c7ea832f06a20dbc3fe804503be18fa022c00f02621ff47b2800f03721a540b1815903e611cc4a6804486fb18fc31e85650736167a098c00f1faa0cbc1a8836f0262074c34941318d2a003c0f984730366058c0ac81b9020e01167d08cbd1886395438f8037007201140258d110262319c1be481d8b4e18c430c47fd880e1a52098cca9197a03d409847c590c60cbc5ac836e8f3307ac5f746958d2a003c4df87439f46) (ReplayFast.packedGroup 6 0x23cc0f3832110521c6c2f588270a52055c04088671ad62362094c98504ae213a047c129011e252c4c48241121e094c181408f825226140478949048224340d68290811f023c0ff84bb127907fe12b824104a620ec0d68836811f023c4a1893d0bd215d440f88e503fe05c445941ff9056361475288fc811f023c1208901035a094c468408f86420d042dc8b17049a207c41388290482094c294871b06ca0b5c12c84ed10ca055404781fe84b309640b880c500a223ba12cc171120d07fe6a780d503fe3e1412c41ff915a3d2441282f683470d044198e9f0f221d5c60a41298252068c4af8961127a05c412b8844834704a40d189831296262412b817110a5068e1ed81ff09be12ec2dc834104ae093441f88390482094c43281a3107620dc0408d83107907fe4a2884d130e24cc1a0823f049602240ff890911e221944d682d903ce16cc398891e87b704a41ed817113010f6e1ed8129092605c449844938aa217a4414871b092616e443280810aea298c120817111de29046c189068927124c2a8c1711285124e3f9817112390f6e094817112f904a64b1849302520f6c4a5880710a50f6e1ed898709bf252426cc25710a10f6e1ed89331ef620fa1edc3db09be12ee7bd884087b72514426808906c504a624980d507b604a425d86f709b10f6e249856b030e13b42a889331272249c2dc83db129915462a8897b13122ca43aa85e88ad7124c25d856b12f23c5c49b456b89da15444978933124e16e44a68865103e0a4c0478d4f1e920bdc095806e8aa33c5c4a084df12e9124e45e88b3118623042dc83410aea21940d188ab0482094c0408e73115a360c4544129825224cc49c8927126e16e42f483db8aea219414988e304a6020447d8d83119504a60948987131e25241b182410102024448688f503ce35ac148c25311b504a6094894b131219442dc88f710ca09041298081121e360c46e412981aa143414885b90bd20cac432881f1aee023c6a78f4905ee04a403742918a1a13b4350894512fa0c842ba83631a121abc4788081092616cc1ed8e41135a298c0c582910f1a15ac4b544d989b224dc49889111f36050449644d989b225244c0892309de0b640a0818b022625ba26cc55109b2050426f893f1f36244a2a8c97d1286137e27683211a12253226cc945123e26a416c82908977252c4c4898f113a203426c449589ca3ef2248cdfb0cde16ac15480d71b6911b627d866f1ee111a628287491ada1d4c41587cd10523a7c7c0852483131a8c1a4838f0f121a04341818888c7147c08b80c505a61f2219dc6df0f910c7617587d2856f37d45e742a78dca14ba0d7c6a706ba31ec0f383330f6a03040d78e491402269212ec5e30d6a17447d886bd0a99068619981e7142211620c4c70b0e6503e651f8ad91ce233ba045c6db14fd01765368608806f092c4224035849a23a2001c963006a09740c480030c2e00dc01a805d0342022c27182a7131216f476f80f915610a9e01b803500ba06842828ede834321342a88852806f00d401b405d8006062401a803700ba022c0d080d1001e1484054818101c61bbc605846c80bb138c429850508c500de00788f2806b00d4205840f0b86000c0c480c510460d6c7a5813b006a102c207803702de138c2b98ec307360a9c24881e3127624a418e8ab101221a8c1a0874909be20ac3c182b7016d00de0628ed112a6392432381b4806b0624001835b018a3d2c09d812702de208c2718035006e017424a82a280bb138c02e833b0fda1494282824d13110cee47188f7063e0cec4e786a30a0a192c2fa8525045e1f343eb81e30e361c3415b8a6280bb252c4728551128900de7298da50ce217d44a589cf124d00d60c4800306b603147a5851910463b443078e7d036a0e6c6d88e151dda0f24245865d00ba03c40408035006e00e402584690cea1c7427184bb0f9a07ec3a24675854e1f94475467183ce369472481b50bea35ac3c58925057a24e230bc61701a23d9a328c575049a29ca07cc0f90e9d191e03180f08be3104476f4189831222fa2a8c5050d3506260c48ce08a9f093c42841898a9e269c0c484e30a0e17c20c4c551031117c629285b18f9a35b425e45519ca6000a2a7c18900060a146ad44c9956223c20c4c1891ab5124e4c38fbd12890d0e4c48853049e23da0c4c18919c2141c249898915661f346b689730006079c19785070926262455987cd1aa235b4207834f09c614842f4898f059624e41a185850d6e049c0578e5d099210d42a786490ca239dc1bb454f8a2a125c1ff8ea3035e16c2264ce5d03ce0cbc1a7819f0f3e02043c089250992001a249c4930f96000c3e68d6d069e04dc0f384bd956223ca249c50709c6149455989a28923102c1cd895888e30e6c38e42a78736239a0c4cd5b0312338212ec40b08220e6c42141898006062419886ef054d06264c6850704ba11b4205839b0312255a236c4e308c71fb4292425d84ba23ca21fc2ef1ee510b63078f6488430d54725437d8aca17c218ac4711ed10be67759014854f3dcc3078f8d0c1e0df20edc3311ee60d3c0f38493062a17741538a5703b61902166cc7b099216cc7248b648597032422d42a78bba1322143c32b09c61a62142c5170ed5098e174800684bb0d3c0f38ec2805324d413289208007258c01480030822213a0c4c4e30f0e)) (q (ReplayFast.packedGroup 6 0x68c6de898b09da077c091884f04a22362091c50d0c1e079c0d6888703ea219c2f5878d0f1e20ac09b8d51083e396418282291d1e19fc70a812283eb079c3988d6b0b6614f20efc2bb1319068e3078ed103ce0aec6de80c91d86385418282fb06aa06d4443841f117e079c4c5898d0a1a35ec417878f1cb2298c33f82d710ce19540ef85390e6100de01b8962830b17643204037806e251a047c32b030900de01b808f121500de4bf8051006e00a207fc03b01fd048e32b8654806f00dc485823911b100de01b81a30245077e0c78d6b11fe150457641a386821a8c6de898b09da0c84485829303be1abc3588871060e16cc0408e411242068c419827f0f1a3a7c3c18d4f04460bda01bc98d0e560d640db402992fe01440ed81f5127a23a4014803683eb07d4472809103ea23940148841048e23340bb86ed09ee183c53f8ebd1eca3a1a0fac8f30052092c427402992c600a44a340918aea2522014c8f304ea00a42ba8171012100a627b8275054a0d043518171117e12f43a48d4f1e920bc401482590b4500a627b82f1124205c445f824511b206b449a8029025e07d44bb814112d90a960b886ed0aea02461a088c11562024455783630e920b5c7c2893684eb0aec2778ab101221d3c3a98771105209d430780c91b620a92178c3350d0e36543338eea854b0aec288860f1cfa3af431e863f079216cc1dd839d07ce05041b942758dda1e1c4c74259835a219a0efc3690e91076e4a388f30466242a0b0c6ef03b504866db882f05ae077a028c05112fd018636f837680a301440308985024205d40b081d183a2213a0ffc24311590746121890a82c32af4378833109ee1a940ba834f03ce0a3c12c4121824223c40b08909046a05d442641618d8e04844c48961157a07442b685ed0b56152c1a784c90e92353c0b988bd02c20bda090c1ff024223a411b8900824307fc36386f1157a07442b685ed0b4e05d40548121121e083611b88f6824304cc63c85f7024220ea0ffc17503fe211412788e883ff1bc40ba80a9026607fc090883883ff1a9427b83310de22af40e8856d0bda16a40ba85b30a220d3c2a5824f049200141b78837173e1374082827482c302bc79d406180c204064c28101128d04862098c7282030934479406182020184090894511ae08e4484412382e222fa090c06102020482030c985020201844e0893c80c30404028812303fe05844a5806109de083445981710251083647e8337170e3a94420882f1062018c6b6875905ee02bc1cd80f11282020478b81530f02249c084831d122504064c2896300a2048c0ff8061041a079c0bb814b06b60ddc53f810107361b42106c1ff00a2048c030817104aa263445f81ad126a3c5c1cd8976840f0ffc7e6416b928e023e11f884e80c30184047409b9a1a34741d48c3c80c3018427b852d02ee0a3c352839d054a29fc1ff8dd480c314d40b884f700c21444064845b066e081c040809b012a03bc19f816b0b4216642f184a482d710340da8081066e1a940b5820d0326063c172862510ce0bc433c83ff16e238ba0b5c4ef15d607842d9816b073a0bc45d9801510da0abc1e4810907ca33c40a9420781920cdc0f382110aae03c2030c33703ce018427b83370606081c172433f9276256445a836312510c0e35a8b470f3d0b6e49f8113122507fe0ff805085233be453f41ff83fe04a40bb833709ee36542d980050d0e15b435281e706b615543d141ff83fe0a4404741218242231c12988fc85230cdc27b8d950b66001435281e706aa09662aa879e83ff023c19b84f71b2a1a1c2b681e7052207fc5538219190907fe1788867066e13dc6ca8cfd01aa07cc0ff80eb01de083412c4291866e13dc6ca85d10cda1a1a12ccd01192230c466a840d008626ca12ac94704a623620ffccfd18d60f7c680412382460142094c12911fa1fdc41d41298482090c4204123866e048c047c08f1215048612087fc811f09044a3405192fe014404781290242258447485bb02ea206c422412182420142099c089012220e2094c08f02ea04840948173116d04a6422896102521bac0994129908a2584094813392ce3e0c5c38900825321144b08d9d04862402090c985011e05d47bd884e811f261c04788f502ea153a047c1210266263c4c38175011e25944288b87121a0d3c0f381370e920db4003830b124504860ba885112ca04a44c381210bde104c697412982ea21444c3812912ca261c0ba88510266263c0b988c109de02240f38453069e04dc3a4878112460bbc12a88da8267261c0ba88510d6604a6121890c811f05cc4604051811e01444c389490252093447a4129930e25240948241121904a64a48e5309b10146047894700a225f41208a23120d01464b1808f128e04a4099805103fe05c42ba88aa83ff394c4c2824104b10146094805103fe0a4444689088523093412088de83ff07fc1268253035a2312028c051130a0586120890a80a3261419f8321162e207c41482531a9e1c6c1b282d700a202bc0b0850b07ba25da099c947025204cc4c241ff8aea23c2099c4ed06422c5c41388290a521c6c120813303fe09660b888ac83ff05c44588f7d049a0b6c73988ab11520ccc0c78def1bb104ce414871b0482209c2948321049a094c2f582d703fe23ec46f88c70fe6271447c81550102063c084813283ff) (q (ReplayFast.packedGroup 6 0x6a612688de80930124485412189ce297a024c049124103663e689ae8093048406c8048831308dc4a24107820e1f32091c6a7029607740d4410789f235b46a88da910e20b8412d81090102195c2d983f909a60812024c84f0312048c08380488477140c7f584e70a461f34545898a820f0b24007823b061e041c12186e506c50c3e164851f014e090e121898684770b244de850309ca08ec08385250f9a35b4786896284770b244de85030a3e1a9c0a5823b154619cc4c284e5083615ec29285b30f9a180c6cc423b89ca26f4281800f1fd6148c3e68d6d1aa221c46d482e104b6020408486570b661ef411d88d883130124164830f03122132187c12300920d0c37282c9061e23d4127898686d3065c7ed435d90e2096c040877a8687012442786cb0486225a187c985046b2c2c479420589f211ac2374189846e20e20b5c4c912c1048e02481210592217c42040f7853620e2073ca87124d0126024812101b305bc4a340898296147414981688093048407b80d90312213c2828003009226f44ae85f111d9012609183490006139c290816b12c61044044855d09461f4439d80e700920c3c3c28fea82d7048c1a4850509ce14840f8838f0a461a143e8873b12c6104404480e700920c3c0b5852f12690626427898b0afa258a091c4e7130a297c3f78a5881b3000c273852110a6259c4a5897b0822140c76f852511ee1f346b68f0d131e08d437780d9024503de0c4820501ee08d64298243131103de273834901ee3fac10dc1f10bee261207bc0f7046a19bc10d88f2846b10f41a4850509ce25dc1a181f1071e148c2fc85fb0bee1a043e68d5114de0cac01186610d5d03de1a4850509ce03dc7f5823481ef0d2428284e701ee08d428e814b0d4a2a8c21984990e0103de1a4850509ce25dc1a181f101ee3b842fb88a0868725dc24c849d06861ec42bc88508687139c52f89870af2254a102c14b04c2003c1a1800f11e60d2428284e7046a08143d642359dc207c42fb884c840b139c52f839b1385062611a8369031208144c64295879a0df211ac51d02961b3c1ae42058692186c1eb84e712ee262c1958205142607c41c780230f9a17e42fd86810529081624c849b093a08147f585df0a3a052c1498579112a0de43d0420586e623aa0c4c51d029607cc1ae89770a0606244c7820506ee126c4b84205864e139c27c81e514261f346b68d511a0619dc35841e5893212742bc89588313052c28e81f306ba25dc11a82051fd603de1a486a303ca0c9c2738a1303e20e3c01187cb0f9a1f5c2fc86850b821e0c6b6818901ee0552102c9770a063a641024235829614740f9835d064e0f3411a84b7004616cc1becb6107390de6000864c846b08d4428436986d226321bbcee110a50da60a58261001e23cc28284711dc2213a14acd510d5e15642e342059dc2214208ec6e1113613f414a811d0bb6192433c82050c810486090892086c3102423a8e42853b0cd41b441218242242a149c3cd05c62bf478283891e8d0a0655888ec83d709044ba412182420b2476041a986be1a9c27c82810525067620a89568243135c0908ec110de263478e84e70bba0cd40ce800312ee3fac1c78685006224d20cec5dd066a027c10d83791b3639040d48667053a07ac0ce4121824226320f4c1e90fb9048643784d70482262c1bb8003130a031c18f850506660cf409083610a420df407886fb0df218fa1bec08101de219402087de86ef135c437898b067a0c7c2828333018e14743d081218bea048414443738af2239a1b4c66f0f0a3d5437e43638a421e142598feb1a450d7627e83350d923d3c7aa8041089600b473d43598c1a18fa19fc5b3190d0c0e1c48ce48337066c10bc217074e026a10bc3a1075a0ebc61b419b833630ea0c7c05f0029021e0c782ef010e21a4333879e842b0cdc3378dfb055216cc00280d680630d5c06383030272392410a821701e200c4728431d813e277a08ec5db0dc20474230430b8a2a0c1e4368d04860b145443e4303818e370a172c0c90a2a0b9217dc2e904d2406c2cd42f186b6052c28e8a7f079a3754149428186be031c6e1828102723412172c3cd18ba137421a8b8a8233269427e866f02320e2c3ff40cf818a208c53f81391a0a0e740678da10706054215dc38b07e909461e68250854b3d2c1e68dd4852714740a583cd018e370c3d984dc850319cc6d0425190da317440a8250801b043400642758a2e13f435283cd0f4221b40298d0507f21f8408d81d7086a216c23342598a36032479941fd83fa1532128cd05104109163438d950ada0ff211cc5e11c39088e186826d1e7507d635a8bbe83bf13ec1728e1f038f07ac70441a383ce0d7419b845b01d6099c6ba874b0f3d04f60f48e6c80a31a1449a40378bee242a014c029111a2512014c24110c5009e028897f005200dc0ea896302ea071c0138173117d009e6de86f30a1a009c485884f1e1a1654604402790a2243460487571ada0c2c1c28923021208ec01388da824708ec46e403792c623cc014897f00a200dc0ba8123034604f40ef81731db623020efc03703461bcc55887491a9e0bdc05785110c1e102431f863d07a60df20d1cabd0baa1bcc1988f7309ee183c75e82810c7d048e014897f00a2077c01bc17511e6242c11a884e805325fc0288029006e251c4b18ed1117e) (ReplayFast.packedGroup 6 0x262c4c28b4b12c503de152827700a606d4134813901ee39240d040f782be02e40cf81b504d203dc13b80530bde0b140a5835b04d22e7c0dd831703da275c0fdc03b017e400a0ddc42517122fe40dd81fb118903de10a819f019e11cc13b80530a4212cc7f583e517ae1f3422c8d6d04aa05aa05cc2a502be09dc029835b025606d473481391a0a021407889d71ed602e401780f705590a9610a8fd482bf08540cf80cf08e609dc02986a5066a1e1453f82a50dbe11640af42a594fe0cd4352835b029609a42108139173e07b400a82c51411057e17a815e814f1a940534215833e073e29781b4833f067c0e7852103e6033c239827700a6085437f86fd10060cd41ad814b0f920a9c5cf83170cda0a9417581cd0f360512152c3350922229a10ac27700a603440e7827700a6067c177816f137e0cb40678473042a1f2415382b70545085629082ef02de001c1968a7f035a1b7c10a80a90a4212cc7f582a4833f09dc02980d104ee014c0cf87c90f8e0a8a153c2690675067e29086fd06da148437a86fd04ee014c003819f091a11b20cfc27700a605bc0cf42a58f8631bc0998844839f09dc0298521039e3d1437e41cf84ee014c53f816302de073a0f9c6a70d4a1bd20e7c27700a629fc0e782ef04ee014c19680cf08e614840d686df03e63d1410ac36906b6052c37a869d0d4a19bc18b86dd19b907ce067847304ee014c0e782ef000e0cb477c8b691c4a028c36f8f4505561c142908e630de907761ad814b173e19b415541cf86da073c196827700a60d6c290800703ba1f2437a846d1bf6113411141dd84ee014c00381cf065a052c29081dd04d211b437a8ce3044e1f1c5aa41dd819e11cc13b8053000e0cb40e780a50289073e1b6827700a6067e53f80cf04ee014c00384731fd61484259832d02be09a417d8f6f062a198c158415f9df21b7c7b740cf92ee09dc02980cf1b16000a06ecd6d1dd22a2c50740cf819e05bc096897704ee014c068814b04c209dc02980cf02be067c09d852108e20e6c25c806b0b42327c6918c491a6a0374444419f84ee014c2908f450de9057e13b805301a213f4352851904ee014c1ad814b054904ee196843e825b000c4bb4117818a147c23187b5022e1f2418682ff169a1d94157872f0555033e7ea80cf12ed04ae1ad814b03ce0ccc554809f14da067a07bc4651d35033e13b8053018a0d6c0018f4b104604ec68280850cba13fc0da40a789fa021e06782f0810b07b43ee405383ba029c281890b0092021c1a6826905d2014c07b852f0dde22fc1a381cf087a02141ee898b131a258c6508286810b1f2c3e68d4f194235b40af8b39131e04b40958084839f0f943e58ca1131903de29080f70dea14ba07bc2e904d20cb4239852101ee19bc6fd870f055215c438981f3039e17b42a5869683e70ba4134834d042903de23988bf068e140c7f580f70f96284a07bc2e904d20d346a787b71942057c4b88127085611ec51f405383ba1ce404381dd014e140c4858049054e03dc45f805303e608ee4c28ab312c507ce0f9834705d209a419685030f961f346a7815f024e409454582e9065a261c11b88f5091208f446d4053814e077404382a709ce07cc0298dab07e9014e48580a703ba021c02482a7117e07cc1a382e9065a140c0af8b39024e02bc51f826900a62d441b481b283e70ba4134832d08e608ea07bc2e904d20cb428183d30f961f346a783f3068e03dc62b815f167207cc4268851025a1aea1f9ca8b11810f4e1e983f281ef1f2c3e68d4f1aa2315c42680f710a1021e0538049010e22fc206c9351e2e26321e9c9850836213a043c1dd0e720774053890b0092021c1e984e707ce24d40978585130a103c4b143e78a0622f446083a7116d0f4e053890b009222fc1a383d3126a2ca46a787cb07bb0f9c1fa43d388e63fac273829706c704bc49a408788e6051c29086e507ba12cc7f58cbf06c60f4c04381b086c711cc372861f117a22dc207836287eb140c2398523096e262a1f9c5030a4a0f9e272898a87cb26bc28184731fd6148c272896e857713e41e680c31a0a0aec00a43df8d4e146c78c41cf85d209a427c832d1bf619bc2268f710b9e0aa41a6832d039e153456f8a6d02f214ec5ae80f087bb1b943c243db92563c5c4b343d3825e238c11b8932814f029c4bb43a7881e16e42bd439391da08dc4ba43518bae1902053c37906fa000c0ee80a706a20a74238800309ce145428385230f9621fc4c643518dd208141a840a79216000c14e84710726139400180a701aa0e3c0578c5d0bea1a3413a89888727000c053829d08e2000c1c780af04a2317427385f50d1a263a1c7c34709ce3b5a053c003068e0ddc0538471000614541bb84e70a0e148476b8523052e02bc3e6812718ba0e6c6a884b9072623cc14d8984814f000c1bb847100061454053837709ce0d1c2908ed7052e02bc0938c5d073612e41c78393813e1b5444c438f930e08dc47a438588d205521bec04919c10de602488be840b0cb410243778d4e0fea1b9c32b0f2d0d0e0408b4e861f17d46cf42c9866a0e4a13ac4e7068e141c14b8ed70a46011c05987cd1aa209d214ec3f304c109d63be86aa84a3145435284fd04ea0942121c6270c5a272a041c393053900361938d0301060554010800c831f063c078420585de385a0eec0491ab5))))) (q (q (q (ReplayFast.packedGroup 6 0x3600688f3015a00ec07c879d012503e601d827700a61d8c00680031fd60034001802f133a139c29187cd1ada067a041c8bb093a22d2006c00d093200ec29080f9010603fc7ee8579131503fe07c800d093200ec13b8053085e201407f898d0c1a145c703868f03ae337472740ff8076003424c80f90a42020c4c584e5005e22fc27c842f011e20bc3ab830481f30034060c4711fd50036290802f02f600ec13b805301fe18340808507001a13e4142820514e216d437480f90996133436c85d70232167c711876506fe0204237810901810466374835881ff1484017817b0202148401d800d0106046407f840d12ed03fe29080831316263427280fe8233139c174826904ee014c19685070a461f2c3e68f851516263a080c02f117d03e63068285040a29c42da86e9099a1b6431c8b6116fa167a041c3350cd6020a006c03b0c3600bc13b8053043a03e4006876309ce22fc4ce8523131a1f341a58d5103e226d42bf898b11e60ca401186af0b6e1564322400d807609dc029876308e600bc13b8053117e2634080894709ce141c29187cb1a9e3d2417b804706961f346b6831f06f6216416b8f850019040601788bf131a139c07fc27700a6141c29187cb069e04dc113822518b90036496800d11c503e601d866b012503de272832b0709029600183db12b9024e0178d5a8077029401d802f01ee02fc3e68d511ada05ac25e809281ef000c45d895d12ea23b412f8978817f140c11d40a5805e356c13b8053069e00ec19a8003005e029413482e9148e267407384e7017e148c7f580c91bf611b423283690bd902fe001899d0f961f346b6816b08aa3e144b3869b11ed029605f802f0076000c13b80530f0a3fac6ce84e7000626740528522817f00ec001802f0dca26740528985156625741ed88b6814b1f2c3e68d4f105635b422a809700a20f6c5948a9b13a9025e001828112b900ee01d827700a600bc290809702f60d5419682e906dd025e290802f02f609dc029803b027606d201dc0e701ee14840f9802f04ee014c0bd80ff007604041b681ad04d20d3c1968097014a03e43488d050016005405f8b968203148413b805301ee00bc0bd80ff04d20db437a81ad08d9030627385230f9a35b40a9403b84d20db41a7832d012e00ec15f868b0c2607ec430409783da03041e880971b8d03fe07380f7005e09dc029852102f60cb408082590dea1a742268f9f02a100ee0f986f51bf619bc2d9800501fe00ec4ec40ff9bf616cc002844d061a088c06080eb023103de073827700a60964080802f04ee014c29086fd0dea0cb41b684fd01ee06b409540f781ee1a740a8854b01fd05465c581fc825709a47b886670d2e03e6134832d01f103fe336826d138e03fc155410184ee014c080825901cd045e2dd8864820314840f980e704ee014c37a84fd01ee0b940a68d05001503de2a3823881cf1484017817881bb094c12488e4819f3de43e640bb92ea250412688ec812723a43be896480bf130c7134045808a309a02ec0e712950106239869d00a20372017c27700a6024c01780410202017c3c2805d11e602b64b18575131501761ad814b03ce2bbc199805d1551017e13b80530082033c049802f015a05bc08080f7035a140c239814b0a4212cc7f584e717ae148c6ab87cd1ada02ec53f84730272045c307844700be0e7208bcc49038a0b1468340f78a0611cc34e805101ba1e144a38963131a262c160828681bb14842598feb1a750146028898c808309dc029802f0a42060409d81ce805f037413b8053035a09dc02980dd008205bc2908093019e11cc08b86f9005e0b140a5835b04d20cd45cf80c502da132c26082c7138e0be2017c27700a60374020816f0a42024c0678473022e1be419a814b1cc210840f680c508b609a4080900501e23da401781508083037413b8053035a0374134827700a614840c0836d065a024c13183150081037606e8093019e11cc13b80530a4203dc0c081170df21a746fd8f9f1dd503de07b80dd0126033c239827700a60d6c0b78f8906da1a747cf80d1065a04ac0af822f0c6618240cb8b15017e2e0403340f784ee014c06880dd0126033c239827700a60d6c29081a105ea060408b86f90d3a37ec27d8f1d1f3e175407b8f3a83430374067847304ee014c196836d000e02940a28a7e833f12f44b140dd836a037406784730a42024c080827700a6060408b86f90342067c53f87f1066a03141ad814b0dbe2da47128b9f015619b415781d901e1068613b8053019e11cc0cf8a7f066a1b7c71281dc833f033c23982770522014a07bc335061a07bc0fa901481bb033c04986ef07ca1f3413b805306da001c0b7832d08e60a4453f8d510dbe3894155865701ba03da0afc30d06d23372095c32d0c6a346c18681ef20361532080c09304ee362c02940f785c2214205dc8d11562231205cc32709ce0552049c27700a6034413b8053012629fa01ac0351279024e0cf80930f0a09dc02980cf017204ec05d8503128e0c7c0d040bb84ee014c05c8521033e04ec0c0812b0201024e13b8053017206b40cf80cf08e614842598feb04ee014c05c813b03023be47128cab0a4212cc7f58c9f01aa06e40ac821d073a02ec1cf80630e6a3124391801b012502e610a827700a61484401827700a629fc0af80cf0a0602e407b83190343) (ReplayFast.packedGroup 6 0x25b445f888507b90246290817b0062362c0484035931a11cc0188341131607a41ee80348123024448589470062047410289af07ba25b2048c90b128e21bc0188521131a01844c586f9061e110a030c31d006100d613b85210be63fac259865b1a7100c64b18035000e00ec018850700c2248c1d3891e80c300c4283803500c21c844c240618076262a01ac05d0e7200d202ec12d006a01841a7803b0062141c02e8963131a079c09b8287131501860038921007600c40d085071216258c4c6898b06560a1c6a7882b02320bdc74f8a9b0046033c05a80b30bf617e434085bf0a8900ee00189770076018401880bf0f96353c59489348077000c4bb809100c200ec05f87cd1ada068c0cf409180c200ec01a89850dca0cc47c5890b047a236201dc00312ee01840188091014a138c01d8934812300c402e82cb0121025e24d80e08123258c030890b131a04c44c24061806a1ce401a86ef0062000c2908061069e058402e81cf12f623b404b81510e9204dc0f7867b0f7d01764b1898d11e6017425e4061800625dc03080350dde00c40018159028e014434e83631991018601a86ef066200c40018f8b09ce018448588d9046223ca030c0070dde141c3ed85dd1fd618f429185f50f961f344158d6d1d3e223a02ec12b02a100d66b28031917e05bc290817b09ce001c001814b006202441ad80c5006a244c48f891712360c7c207824d0a0623845a58aa9124617d4030878b0f92249201ac0c5000600d449e81d7128a140c3908ab30d3625243e588e508b606bc41586df0f92017201ac003016e1d4405b80e7006a2582073c5b1017d02de5dd8aa90bea139c00180b712ea073c0e5897a816f2aa42fa84e70a06039c07980b70f162624390898e81cf0d6c062814b0006018453f4091806202441bc409591ca062447e40918122000c0fd80910a0600a448089090d36237a048c091128e139c001809503d6241204ac50301f2039c04a8695016f02dc20787f31322261a07cc0bf0f9a1f5c6b6871b1efe1fcc76088fb03b2240a073c0e7012b025448040e78a4a0cf412081e9130d025648487211219024604a80e7012224f447e81311289039e001890512ea04c40e74091812a0d0418d84e701220cdc09c83410a0a14943c580f903d217dc4c3409583ea243a048c503012a031c0738091136e02de04a80c7081e102c499818d12a502461a086a30636000c29287cb0f9a1f5c4158d6d0e36055c0aa856101020b7413d81f70f12077c0f181fd04220d5c0c887aa8063001c0188921018a3b4405b84630cbe1f240488127057a238c4958575126d02de768894709ce147473e83c9033e000c4c68d6d0f9a1d2441586a30a0a02dc53d84bf08ea25da079c96708862592018c03106f1024649e809111c900c60ed803106be031c2e484871b8500c601883230006031c28e821501e607cc4a08979039e1c9c4bd855f0a0a063a0f9c51d018e0c8c273850303e624f44a589490abe0a1c3518349105e1f3414486cd0a4617d41b041f389ce0cf44c681398a06147406386a301ce04e441981e9088602dc29185f508ea10241e48efd097e1e3c0f98364827302540638965126e102c1ab813912ad063e0f68766831b0d5c09ccdc3027239240c740f389ce000c079894112f21c9c4bd81e9203903ce063851d042a0c8c27385030a4a1f2c3e6882b1ada085c4a5894900ba055c1a484a30e9a0d5c040818d1b8603cc078421789ce140c1028524842b139c0018901120a23f4487890d01f2140c1a084430d4620cc14385230bea0d8405b4031866e177401881b6840b0cf40f4898a83fb241447e890f01ce23ea07cc7d70e361f3419188fd121e03e448641fb872624120fac71f129501860f3845b00c107b618f81ed03be07ce3a4881f1eee149a0f6c27b04fa31920f4c3230f9a2cf43eb41df86921a8c10f41dd9c5e09ca084c095002901de19084e50a0e0424361807683b30cdc27d824504ba0cdc0ef41d780062502094c61b025105ae28e816a839f000c4ae41c5805a3daa0ddc5d70b210476164811c836b126410b41af8296131a0d0c4e7004d014e13b8052827b02640f44095812a04f20cbc4fd0bfd061e0a584368303139c362416b829619320a9c4111dba3c32097cd6d1aa20d74047408d8536054c04641119ada04ba086c50711920dcc19584e101ee2b9c23482f71e920434088806f10e1057e19184e10226033a0a9c119103d033e28380cf0a45054628384e313b904ee2d285fd07962002084c4e5048503fe33e89ae81eb104407f40b9905e1d5c3e681090a45023628384e70a4603843e58d4f1e921f346b684e70172340c04680f5001b353c006412f8686340a095c7490233353c415810988ee3d22080c0810f0103fe2c0852481f31d342b040e7950e1c643f940ad893a2502049c5b3000a1e92020cb8b0efe08ba017c3cd1cf900367a4806f05ed001e006827700a600bc290800704c605ea01dc12f1e2e27242c240078126003413b805301ce0ccc0f3802f069e001c056803b1b362bbc0d7800301f21a74028836d0082300c7cf87c5051a0dd479d403b801a039c13b80531ca60034073827700a602b4199802f0a4200ec00180f907ce02fc38a818681f3000c45d89791f0625ea056c007069e079c35282cc80770ccc0f3834f000e05e404f8195101d)) (q (ReplayFast.packedGroup 6 0x3544442878104b61df44a580810b66362447b40218042003a011c023001e0084018803b01170a744bd4023801e00c427e80490166139c50987cd1ada1e04040803b11ee11cc01880490192368407881f9157202f2010c049018e00ec4b8897b02be27a4461400f801e3f5419184e70092262c08985050046148c2d987cd1ada1e04040884f1b123b84479400f822614140078fd509ce148c3e587cd105635b43c08081109e3b842c488f3009226f46c48a870bce24aa007c1130a0a02d47ea84e70a461f346b687810a020204010810b016e141477084e70a461f2c479833100920d54290800f03ce02646c48211026e0a3c06b808b023902de28285230f960cc4024821d001a20d405c8133016e211205cc049001e02fa05bc04901a2070204cc6a50bce02640bc40b5816a139c02480b70a0a148c3e687d71ada1c6c19187810a023dfc04080b90eba008c3a68b110b66298c4758d8905b502660a5835503ce0cbc6c48317014202641378014816f02d406380e70ea620a401d8809131d02d60898505016e03cc05a8a130f9620ac543892c816f044c28280b701e726f427385230f9a35b42808f7f0eba3b8447540b78226141405b80b5108e3b84475804903ce06b47d440e7937a139c01d80f310a5031e01d80b512e102de00184e7018e25dc28185230f9a35b405b800312ee02e407f88470b12256a05bc03b112603fc05b40c789ce025c28285230f9a35b40cf800319c2012405fc08b035d0226596895480bb255c03b895280a713e414980530f410126024890a80a73394596838b017d0126044805d0226014c024814b018e039c06c858912ee258c33583dd0e4a262a073c0d50b12039c4de81cf0cd6262c32d8f9b17fe23aa073c0b512d9031e04481130242261205ccf7f12dd022602e805302de213a02ec5211d3a044c1a480530092052c044805d017200d40b485f5051220bc6a884e908862504130893e8173014c0248113011201741a4814b10823e6c0f481c3108e126413086c080bb0c9427283490a0a00ec02e884510820a1c0f681df031609fc14f408982260d2428280530092148407380b906360904063803502d217d41448db7105e0b646b680f501123dfc4b640f592ea14fc49940c780a60904428884d0d9e1d7a05cc0491082252401a80c701722502073c03b00ba213a05fc00102d502e60738250816f00ec02e86ad000625dc28184e514ba054c43940b5817e3dfa04bc4e700760174001896710a6041c07a4053917e242c6708097016e00c4029829d016a02444bb40b5887a1ab405a84e5006203544ba827514b2126420a812a80a7141c0298031021a024405c8919123623241b98304821b014c06a80b9123e043448c40b99f3625b205bc09719c2014c05b8091006200ec492897b1f3625c42568610816f025c67080530062035401d892513123e6c13a8971093207942bc861112f5025e6708123012e02dc04880310172044614e897881730244018866b063a039c4768233128102de6708123012e014c0488031025a039c4bb4097812e02dc27380b912f2261c1cd819d14b102e62738031023e0c744ba88ed14c2296420a882f0222254205bc053124200c427380b91ada11cc3c08081169e3f741a384e70435025e0298097016e04b6273897912de248c7ce8658816f00c41e684fd0d4a014c29080b70a2a094443680af0186341400a838f05ee36843ac838310623a944cd40b792ea25a448d8a611e863dfa04bc4e7016e247c04b8918816f02dc4b6412399c200ec091898f19c2024401880e7007625ea091c031007626244c7831d0419047e1308251029a0aea052c0a5115d047645b8589115d02e628380b8822700ec4c640d984c2000a01dc0070076248205bc49b02bd02967cd88b880c31f341bf812e807702dc052806111e600ec4a380310466096448540bf9ada0362052c98b016e00c405f80a512ee3e6c1bb896c814b029c05240bf8076251a05bcfd5007700ec05b8259006102de01d8f6d016e33845dd803a816f338401d8739016e25dc7a28002816f213c4c280b7049e23d205bc503099e23ca01dc0b7023a0df405b81230c8600ec28f83e30dca1ce405f8003137a07ea05fc277023e0c8c29084731fd612cc05f8cab0f9a044c3ae8d6d0ff2256a091c0b719c2047630f8030816f02dc0b781d1024502de2908f2b1316014c08e80b7137a00c404f8195124200c44bb8f9b04c225b2095c57912a102de42780b71241048e39c8984823b1ce448588f3046e2612083c5030fb103e66af844a81e73b4c7bf8a0681db164c1a840bd81da02f2073c4fd0d4a3d3c1e6830a81c303241ca40c5810e05ea053c035000e031401a8049000e029c4918091123e140c018825902d224942fa834103020a24316882f1aa21252062c16f1225029e01a8049014e00c201ac0350d5a02da01ac035012200c4062898704b205bc4868241129103160188473018a048c7f540c5806213f41af814b0a06031c1ef8dc30852049c23e87170f9e284a059c09f0bce0cdc6ba403582de02cc04885210dfa00d44a440b38122148437e80310d4a13f43bb88f30166021c48540b38466251a048c0b3018a00c4048866b1315031601880910cd602de07f80b588e600c4290896d020e0f72059c00712410246003809112410296018898b01fe) (ReplayFast.packedGroup 6 0x316c0038279104201d40758015002e39ea00dc05f1ad20fe424b83cf0a85001e27a83ed080e18ec00d4003804e016401f8f1500ae2ae4003800d00b200fc78a80490aee009400180571572001c72d8511076a14dc07480d500be010413584391e0a15342d580f302ee03441ec404180b215dc01f8f15004a000c0748015019a01642bb803f1e2a009400180e9002a01ec02b8ab901aa05dc1968fe90b9629b402081b680af016401f8f150aee009400180e901aa074c03e807b00ae017c42b820b0ca60c5c7f48e7502ed01f678a802501d2005400b805781d2101c3d48405001a1e9400dc08900dd000e06a803f1e2a15dc02c800300ea005401383ef172609e400bc439080e04d2001c059007e3c54024801b00ae01642bb803f1e2a000c00b81d318b601f40d587fb0412080c0048403010e3bdc7f480a480fb316c02b81a7007e005c0e681d3001201f4001808781aa100c0bb8e7502d901f61968fe906de001c379898480af069c02c8577007e3c5401281cd03a6093c02b8af711e5015e01f8f1500b215dc00b81d30112008462d80d503561fec104820308063bdc21c810517160c5c7f481288043016401f8f150092006e1bf8026802f0fc401340098c762b540374003834e073401f8f1500b215dc0128049076a01f406a839f0372074c00b80db01ca325c0878c7d001210f42228c5b14b6326c1f783eb193216343f48d8d000611cc06340098036325c04387bb0f821dcc6eb87290fd6015c2c680091932121408a4017834e073401f8f1500b215dc012804900420ed403e80d5073e06e40e98111002e043c0858113073210f404387c10ee61dd43f5858d04ae18ac1738485187d044e1cf837f07e20fbc1f58c3f0c5616343f48d8d010e000c22284731882031e35c85110806031a088c1a7007e3c5402c8577004a01241da807d073e06e40e980df182e18bc2c687e70fd21cdc6c68087087a316c1eb8076821f3aec227837f15ee02a2086c82d0739042e60d80df181d01a60088068806300c41e38954820f0eac4aa4101863a009a07fc083056a1cb2017c511005d03e62eb8f0514ee3eea07bc2b31e0903d60b8800e81e70d9c1b58316811f13e4278832b1ada3544047815704b6134c19f40e78892227a070cdbd0bb6114437684f309ee144407c40d99f662a0a067c62f1a81031e31d806e818b152434b40c189ee003a05fc0ef038a0fdc1bf8068817b1fd41398142801b13d41e6800c817305d400740b781fa0e72011c0230a9902d65968282815b0f3428880ac816703f421d40ad902a1022053c4f50e0e2b32052c105062d026e27a8ce48133099c04840978c562f9a048c00b15be02361898301000a16cc384408b8ad215ba044c6210c4a189c3178d3c8007000c2534087800612a2041c003084501de001841c80e7000c425406f800629aa030c1bf037a2a6202ec5651ac5009e00180268093374422e807e8077142435184f10d3e15d46a7882b1e920bdc54d8e9f0d0611e425f8073027500d604f8acc8063066c0da803101360e9468940318762407a010c16701be0394608400f800625fa006c51109b9001e0bf8003800e24840068021001e000c01a80310092038401884990af20e7201ac0210092000c0078f9b0062038404889688007003c01080310006003424c80350af20a7401880490076041c030805d093a25d420a822b0af6060447685b3016a02b202ec06101aa01244a98951014e020c02e808d12763e0c47340618076057201ac00f1f3600840188049007625c44b5850500c225a4064839b18ba253c2fa84150456110c2bd88eb006a24fa030c0210076003c7cd897101aa012405380a501ee023403b82db1f0623aa007c021000600340188061001e255c24e8110801f00c4030811109ce018401d898f0062029c00788c080c33a644b7849f044100d62d980b4801f04640078b4e8043000c00684990092139c0898505004200d44bb847109f210bc4c584ad011e213c3e68525082e106c52786591b16053a01ac4e7093211cc7f58fdd131613e403083dc8043213c2c4896280070034001803101820a740068003064603044bb804900621264239849d014e044c7ee88bf023202243a480c9079a173c21381970f41000e010833100920034290803500de19ac377800302f23e5c2168fdc80df139c0898505010e26f403784710a0a26f40378ce102960362043c03b00a2213c4c2893508360b7a01ac0210662012401a866b02c21bbc04b8f8b109e23cc123858911a101be42489850ab623ca01ac1130a0a00840248521109e26142c4855b12c6026447940219faa00c427e86a500921484062400f8e920402006c4e7006a141429187cb06461a8c010800d001e01240378087068a09940f887830bea078c53e88be810f05bc458406f89ce00d428285230fae1c6c006806f0fe6251a037c92710ce1e4a01ac035001e00c401d898f1f3602cc0458970806b003c010803109fa1a94024803b010e230a010c00d001e141c06a8049043a00ec2738323019e148c087810b0f9a0ce46b68ed7052e01bc3c0400d8092087400780d50042141427385230f961f346b687810a02043c085800d117e00d44f48976816b027c6c440239c3e1af2010c00f00460084018803b131e022c059c4e7009200ec0488a13014e26243e688c31ada))) (q (q (ReplayFast.packedGroup 6 0x3c0638511004e278c04a800f077e101c1db80f1013634142b280ab103a05340104095801e009c0638511012a278a063c00f0172009c27a861b018e2b541ce80eb0002099c410800d086a215c01440c7804e02d60078ad5076e03ac6dd40af8c36009c04f8028815b14d400740ab8aca29da053c027014b36ec007407b80f61662041c5870fce1cdc04140a19e0a009a04cc5930309025e1e6851501f101e603c8097175e0124547409780ae00ec54b407980f22a4a029c14b0a3a014a012c98b128e23cc11980248043046c31a86e3004235fc4dd8383001a10e4084409580f6204a043c3ef060d010e021801d803a330c314407b801e15a42b2809b004d01e65d5803f178d01ce0648ad480df34d401f8d228013002468b8d2300ba3122004c0091a22015c61c4009801201cc621405b89f2009a02ac4eb12dd00ae007805b005608641ce402b80b600ac0b9817500aa25dc45f884f121625b406c88f28057009c0b98175010e00aa02ac027005e016c0b986b3131a05d40038027117e213c479896d00aa391a02dc6eb131a05cc37880271316187445f404f9116114201bc62d019d00ae00385130d4e009c27a817706a60664197802b13c612c42578037079a1374027864f10ad013e28986a709ea1374641828b0c9e0e040828914806f009c28989e309b600142d98c830782025a015c00702ee06643658513004e13d401585b30ba617941e680051c75001e013804f006e26345688219095e05dc0138777013226ac00380050c5a2f0a003c007001a04143b6404f8002009c27a83cd15a20e7404880fc806f2634013877709ea144456880370002025404c804f00b602bc56a80ad1cde01ec5668ce501420e5c2e688d900de2f9a027c06b106a22a402f804f1885016e0138d7305ee17dc3ab805b121900de4c6802700f202bc4c28037117d01e627a80ad00f1025601383cd0a2226343bb84f5000205dc1978f8b012a21b404c80a5006e02bc056813d1f2a0052052c1ff106900de01b8d728133009c45e861d130d02564c68051028e1a746648d311c6a037c02f845f117900ae4c68513004e13d401582990a6e12d418183fc805705dc4c68353065e0dbc04a802b05de06c2015c98d065e386c289802709ea14dc01582130f320c4c0cc851309ea0f341ef8e3b09022df2015c98d0332009c27a851305e600ac0c98f99079a071c71d8097811a261204acd9d1319023604b8004805f144427a802f03aa3d743798ebd0e8e026405385d714ee0432043c4f50de63af4288832f0bbe367c7cc8acd19ca181c2b483c1014215341cb82e3061202344e9859e810b3f647ef88cc80fb0fc431b803080f72fdc2ce8ce480eb38cc2c7807480a301444bb4079876a339203bce650e8101d61cf807680e70ea44aa406f8b062552027c04f12a9017e20c895480bb0e944aa40598746255202bc3af12a901261d98954807f0ec44aa403b875a2552012c24d0075008e53b8024804318c402e400987422552003c1e7065e0d3c18b4003804e008c02c803f1e2a001c2bb8025000603c401081b703a6027c1f88ab9001237042e5860700bd00a64a380290351008e02c803f1e2a001c2bb8025000603c40e9854d0046009c68283ef0872137420183f10011008e2bb854d00b200fc78a8049000e009400180f1004206dc1da81d309a6131426683eb00f200541ff8ff1004618ec044806f0a6e05d405581010ded008e2bb803f07321e9c03a84872049000e01081b7000e000c02c803f1e2a01240e9857700e614440118ad50732015c20484d30b52153413883d5002a01d424382d1070e035c0d5407584e215dc01f839907c23e7c1e281ab10220b3c06b40578c7602244264023800601cc2888577007e396c02c8f1500920ed429b8021000e008c02b854d00f61864375807507bd01ee2bb80570a9a008c00180730a2200fc72d80591e2a01241da85370042001c379800d00eb10e43fd8c6280af008c00180730a2215dc01f8e5b00b23c5402483b50a6e00840db80070a96169c2d78f0300b202d4137810301e601066fc81768047000c03985110aee00fc72d80591e2a01241da8537004206dc0038399004601042d785ad1e0637dc21980151b8e181c04080571bd6158a02bc84d1122049445140418a9a10c434440238b4e2c743ea8633004610c43d74021800e000c02c803f0aee00840138f15004a0fc4078808500e6005428887a508722c7456a4021801e01642bb803f03a63c5400380211cb614440208207073101062888577007e396c02c8f1500920ed429b81d3034e001c0d68021044e0e6c5668b8b001a194c21c80f31a0a051406581768043009c004c0890011001e0038577007e016478a8003045a0104112802118b633b42a6877f019210e400680728083001c114802118b6016401f8f150aee009452d83ed01a209e400c877f0872041400b8b9715720cb40bb400780b200fc78a80490736008402080590aee00fc0e98f1518b6001c0db827900ae030c00a8439002e15347828ab90b56172c02fc0950052220202bc059007e3c542bb81d30092000c0108c5b000e09e42028407036e02bc1da80730a6e015c009807b019a10ec329860501e6229442a8879110635cc11985f710ea1ea4426405780e60054069801702e6318a020c0590aee00fc0e98f150042) (ReplayFast.packedGroup 6 0xb401180ad0016041a016cecd003d005e056802c8017009c00b80010015005e00b8022801700540058023006612d423f809301e500ce0058023015a0412005c00b0212008a005cc691c0a031c634800b0046008405684b502220004241801e805b04741de8e87003f00cc016801f022a009a019c01f01de00b40058035002900b600f802d00460ee4068803c805b115c00fc009003e00b40138c4300b230e45558032805b000435f803f1a222f0c016802680670004016c02d01d612d2016ce8d0b99007e00f8aab189a0024000802700f600cc007401f8012000400f8bc31a5200b40138033803a00cc746810d0f4100b603d8bc30069007e016801f00f601745d38035804e003e00e800f012e0e7200fc009003e009c1eb807b1dea186c0dc803501ca03fa01ac07b1d7e000458f804500673a3403d801d0c62039c410402d804e017408b8be70012000401680d9096900b65f3800101d50026004802d006600d46948057189900d6024803b188500ce004802d00de3122016c39d0176034401a801d1c09007e65e8027006600b400f8cb9167e2d041008c1d00ae03c465f4045803a18f41f480b6806700b400e83d7003e32e459f8b41198200fc01d8c1d197e00cc71f8de90e0604046638cc90372019c66285530afe03543118082805b007c65c83b50191007e0168027003a007c1b88b3f073a040c03d402d803e0eec08e401f803e18bc660401f8226330401383d7005a307400f8074805b009c06483bd0225006605d809f0195004e02580ca80230cac18f89488007000c0a6800b1a0a0242001c1b900221c0c0d983cd003a004c001807300323414011861507020272001c003037200b40d98e6914fe05da001c1b900221c0c0328003011a007405c80910026171401a4013837200443818065079a00741da804d016d00460dc801d00ca3684009800f0b6618041e6801114ee03f41ce83bd000602b4022401393e600c2008c00f0bc217942eb8549003a36840dc802d00ca06cc77282a30006018400980110306028c05c86f7008901860dc8109001e16cc300801d1b4201941e68d051e620134059800c809b018402681c90881019604389d1034a1594007402d837200b477a81b9005a00740078da10aca27442b28065011a007401a807d0b35019600e83bf0e0601a46d08d0500d500b60dc8003003a03ec3818da1005a019400e87031b4200b40c180948007000c00787b9014902be01b8146813702bc04d407981a6027c03f80790c16046406f84d1018a3c84013801d023f0f3471d40d381a6009a08ec0c9004d046e025863e818b031406f8b7c823301fc36b4117987200fc68c411599120292089ccbd00b23302088c3e91fed043e24584b4821700340134109815602bc1ce41058c8218fc2d980050525040643b839c81e702b432040e78072206480b80e71ded03c61e6801d016d03ae23f800c81b31124006403d878600f2043c0c9079a199477a80f28047021c08080d9004e162c1c4802281b3021c080803d806600f407780d8810f03ac043800107f6009a075c027020203ac07880871aaa0a52043c10101d603c40008795073a0fac046808681d703ac005808d0802009c00e80c7073a03e400a405b80b604fa080c015004e040400e839d0176032c31b8ce48207025c0074101806203bc053409b80b62732007c09b001d00be017800e80ef01dc0074007800e003a070c0e1001d03ce641800e801b003400740df8e7a003a06ec61d001d036e359800e81b30b0c00740d789aa003a069c2b9001d03460a0800e819f3af4007407180e2003a066c80b001d032e4f1800e81932b4400740c7959a003a061c6c7001d02ee287800e815f12ac00740ab8962003a04fc4af001d0236288800e81131bb4007407f8dce003a03cc513001d012e379800e808f1bc400740438dd6003a01bc173001d00d629b800e805314cc00740218a62003a00ec4f5001d005600a8984802f14ac0074015801e009c010801d15aa01cc05c861b006a13d407587e1018636841c180150112099c2888a770f4a005c0144035801e009c27a801d15aa00840758da104ce01cc05c80890a22186c00087a5005221ac1ce401d801e009c04f8acd01de003c013809f159a007406480aa803b003c04f80af0086009c01a84f519ca0f34010861b01aa05d429a8e87005203740468001006e01fc64e8cbd188634bc02580470039010e0078027159a00d427a8ce5079a008430d807902ea03ac000802901ba01fc021862d0c5e312c02b8d328087035464c804b0086349461f80491a3d010e3158043187901fe007851100fe15dc7e640af801e009c04f8acd09ea33941c0817514ee34140a6800d08722e2c057409f801e009c27a85b3000a027c3f08da100460a8204fc09f004e00841f880950b6600140078027079a13d400080b68157003c0ba80ae813f003c013802107e20254257802b015e003c013802107e202541de85351a0a12bc015809f010216cc00285a70bea0f3427a861b04b2263404e85e10ae2032c022831f11b202ec0f082d70cd102760078511171638ec0ee409581de00c2010c00f004e008404a8511079a01cc1df83b70032026c2b280ab163a003c04e84f5018e3412065c949022e2392063cf151cd5025630d807a80e701cc00740218c3600841dd807a8043)) (q (ReplayFast.packedGroup 5 0x25dc093800300862632004c0110012262c11a80048013001402386a5018200ac013839b000603241e6805f1786120a002c00b109d000e00c801e8003002c0008079131a009c006800f0642001400489770096213c125823f11e6242c01a85df0006079c2fa8935005e159c334400f800a02244c5400d800a012c4a34003835a000a002c00f0016005c0048005002605dc0b2801500020034001801b0152052404c8145006618fc29d820f0e962bf200dc08d00160014000801302ee058c06583bd0e86213a00bc027014a02340138001076a032a009c001073602340018005015e0004019852f05a63e2c01b80d7002e17cc17e80bd014100160028026801f00ec0004005800603b4000800d0c7e00cc58e8023000200ec046800301da0004006863f0012101c08e80330b660014250802101ae004c1e6800f001600b40204013811a047a007c08d06221dba004c39b00030234000804b073a009c009848b003d0006005884f001605dc0048089001605dc00480ad00fe00040018027131a003c4b6801b12ee14244c58947011e20bc72c823f00a206b4485401b8016005404d805b01d1003e000896d0016009c0bb8009015a1cfc03e80528013002c00f816301c632243a14001804e002c0008091001d0006005808d000210f4702901718d20074012839d079a208402780f880030004004873f014d0026005845680030e74005843d0012012c0bb8015015a00a40188001007a29fc03681b7030e00e400d838d004d006e046839101ee006a01ec43d0012012c00a8001091e042a004c009021e007a018c031015a041a00dc01d003500b601681b2807700344694035801a1ea2019cf8f000500be39880028047053401140258bbe3e54001400d8b2e000e00180271b1600bc0084003801a00dc0428002801b002c046800d004e00741e685df19ca208440b80250c82012c0bb40258c6a3bcc1e080c8801b002c012804b004e032402781090066181c01a8a770a9a003421a802a806b00742eb808b19c900ce005804b019202343d0811b077601da012c00b10b9005e00580e1004d0056005817c8023002c0bb40038016009c00188368017009c00580110bb60052005c00b002e01e400a4017802e0e6c005401781ea005445f80110bbe263405c8025131a03d445f80dd12f100460058015002202d431d4011802a002c00880ab002e0dfc01886350199004600e8011019e002c00a8f8f0376274432040118bea002c00a8079131a007407a8089117e3a7c4178d6d104202e4040801110e201540ab402d836e3fa417682d480471aa421c800c802f002c03180be8017008c00b8023015a) (q (ReplayFast.packedGroup 1 0x44c240038002261400580010022002400180c3008e001a001c8bf004e00444c580dd0006242c06d898c800700140388d4f01ba02c41a38c5702b6) (ReplayFast.packedGroup 0 0x2000c01b89468003000412b80048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32909 : (runProg 6 (evenMask 217) (s32909,get4 s32909 0) p32909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h83 h88 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u83 (R u65 Z130 65) 83) 99)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u113 (R u99 (R u83 Z2617 83) 99) 113)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u14 := (R (R (R (R (R Z4918 u12 12) u60 60) u76 76) u78 78) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1120,Z5475,Z1120,Z1120⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6708 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R Z2812 u39 39)⟩,⟨⟨Z247,Z4847,Z247,Z247⟩,⟨Z1319,Z5966,Z1319,Z1319⟩,⟨Z2218,Z7085,Z2218,Z2218⟩,Z3011⟩,⟨⟨(R u65 Z446 65),(R (R Z4970 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z6180,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z7711 u64 64) u104 104),Z2382,Z2382⟩,Z3317⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z5049 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1750,Z6518,Z1750,Z1750⟩,Z2628,Z3587⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1158 24),(R (R Z5585 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2053 u39 39),(R Z6798 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u24 Z2844 24)⟩,⟨⟨Z292,Z4899,Z292,Z292⟩,⟨Z1350,Z6016,Z1350,Z1350⟩,⟨(R Z2263 u60 60),Z7165,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),(R Z6232 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z7800 u104 104),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z929,(R (R Z5311 u60 60) u124 124),Z929,Z929⟩,⟨Z1829,Z6560,Z1829,Z1829⟩,(R (R Z2679 u115 115) u124 124),Z3639⟩⟩,⟨⟨⟨Z87,(R (R Z4740 u12 12) u76 76),Z87,Z87⟩,⟨(R u24 Z1210 24),(R (R Z5699 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2150,(R Z6860 u104 104),Z2150,Z2150⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z329,(R (R Z4935 u12 12) u76 76),Z329,Z329⟩,⟨(R u83 Z1388 83),(R Z6070 u104 104),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2313 109),(R Z7387 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3205⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z5006 u12 12) u76 76),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1557 29),(R Z6292 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R Z7836 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3422⟩,⟨⟨Z1003,Z5351,Z1003,Z1003⟩,⟨Z1858,(R Z6624 u104 104),Z1858,Z1858⟩,Z2752,Z3732⟩⟩,⟨⟨⟨Z183,Z4790,Z183,Z183⟩,⟨(R u24 Z1227 24),Z5812,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2180,Z6952,Z2180,Z2180⟩,(R Z2970 u60 60)⟩,⟨⟨(R u24 Z365 24),(R (R Z4953 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1435 u60 60),Z6114,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2330 45),(R Z7540 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3292⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5025 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,Z6390,Z1606,Z1606⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨(R Z1041 u88 88),Z5420,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,Z6662,Z1940,Z1940⟩,Z2777,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1138,Z5499,Z1138,Z1138⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6723 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2817⟩,⟨⟨(R u14 Z262 14),(R (R Z4865 u60 60) u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,Z5988,Z1327,Z1327⟩,⟨(R u99 Z2223 99),Z7093,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3021 u60 60)⟩,⟨⟨Z459,(R (R Z4975 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1491 93),Z6196,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z7725,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3321⟩,⟨⟨(R Z906 u17 17),(R (R Z5053 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1755,(R Z6532 u64 64),Z1755,Z1755⟩,Z2651,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1191 83),Z5613,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2083,(R Z6831 u104 104),Z2083,Z2083⟩,Z2852⟩,⟨⟨(R Z297 u78 78),(R (R Z4921 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,Z6024,Z1355,Z1355⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z7271 u64 64) u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z524,(R (R Z4992 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1509 29),Z6254,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7807 u64 64) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3359⟩,⟨⟨(R Z933 u81 81),Z5318,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1833,(R Z6568 u64 64),Z1833,Z1833⟩,(R u113 Z2713 113),Z3675⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u12 12) u76 76),Z141,Z141⟩,⟨(R u24 Z1214 24),(R (R Z5758 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2164,(R Z6868 u64 64),Z2164,Z2164⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z336 103),(R (R Z4939 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1396,Z6078,Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z7397 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R Z564 u67 67),(R (R Z5010 u12 12) u76 76),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u29 Z1568 29),Z6364,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2508 113),Z3451⟩,⟨⟨(R u24 Z1008 24),(R (R Z5379 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,Z2762,Z3756⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4802,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2184,Z6985,Z2184,Z2184⟩,Z2982⟩,⟨⟨Z380,(R (R Z4957 u12 12) u76 76),Z380,Z380⟩,⟨Z1440,Z6132,Z1440,Z1440⟩,⟨(R u45 Z2335 45),(R Z7544 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3299⟩,⟨⟨(R u80 Z758 80),(R (R Z5036 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R Z6398 u64 64),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2551 113),Z3545⟩,⟨⟨(R u93 Z1076 93),Z5438,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z6672 u64 64),Z1956,Z1956⟩,Z2781,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2045,Z6737,Z2045,Z2045⟩,(R u103 Z2827 103)⟩,⟨⟨(R u14 Z267 14),(R (R Z4873 u60 60) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1341,(R Z6000 u104 104),Z1341,Z1341⟩,⟨(R u99 Z2232 99),(R Z7127 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3038⟩,⟨⟨(R u14 Z477 14),(R (R Z4979 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1495 93),Z6210,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7747 u64 64) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3327⟩,⟨⟨Z921,Z5206,Z921,Z921⟩,⟨(R Z1759 u97 97),Z6544,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2666,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1202 24),Z5623,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),(R Z6838 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2867⟩,⟨⟨Z308,(R (R Z4925 u12 12) u76 76),Z308,Z308⟩,⟨Z1359,Z6034,Z1359,Z1359⟩,⟨Z2279,Z7310,Z2279,Z2279⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z534 u12 12),(R (R Z4997 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),Z6270,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2474 80),(R (R Z7817 u64 64) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3382⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R Z5324 u60 60) u124 124),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1837,(R Z6608 u104 104),Z1837,Z1837⟩,Z2731,Z3692⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4749 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1218 24),Z5784,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2172,Z6887,Z2172,Z2172⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z346 103),(R (R Z4943 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u83 Z1404 83),Z6086,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 Z2321 109),Z7517,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3237⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5015 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),Z6374,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2523 49),Z3456⟩,⟨⟨(R u83 Z1019 83),(R (R Z5400 u60 60) u124 124),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u109 Z1906 109),Z6640,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2769,Z3761⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4807,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2188,(R Z7011 u104 104),Z2188,Z2188⟩,Z2992⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4962 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6144,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7553,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3306⟩,⟨⟨(R u80 Z812 80),(R (R Z5041 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1712,(R Z6502 u104 104),Z1712,Z1712⟩,(R u113 Z2555 113),Z3555⟩,⟨⟨(R Z1091 u81 81),Z5442,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,Z2785,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,Z5547,Z1146,Z1146⟩,⟨Z2049,(R Z6747 u64 64),Z2049,Z2049⟩,(R Z2835 u115 115)⟩,⟨⟨Z283,(R (R Z4891 u60 60) u124 124),Z283,Z283⟩,⟨Z1345,Z6008,Z1345,Z1345⟩,⟨Z2242,(R Z7147 u104 104),Z2242,Z2242⟩,(R (R Z3047 u115 115) u124 124)⟩,⟨⟨Z505,(R (R Z4984 u12 12) u76 76),Z505,Z505⟩,⟨Z1500,Z6220,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R Z7758 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3337⟩,⟨⟨Z925,(R (R Z5274 u60 60) u124 124),Z925,Z925⟩,⟨(R Z1763 u97 97),Z6552,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2675 u115 115) u124 124),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4736 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),Z5652,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2128 109),(R Z6847 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z323 u39 39),(R (R Z4930 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1367,Z6058,Z1367,Z1367⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7361 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3197⟩,⟨⟨Z550,(R (R Z5001 u12 12) u76 76),Z550,Z550⟩,⟨(R Z1552 u78 78),Z6278,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),(R Z7831 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3388⟩,⟨⟨Z989,Z5342,Z989,Z989⟩,⟨(R u99 Z1848 99),(R Z6616 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2748,Z3719⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4784,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1222 24),Z5798,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2176,Z6918,Z2176,Z2176⟩,Z2953⟩,⟨⟨(R u24 Z356 24),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1414,Z6094,Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z7524,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3259⟩,⟨⟨Z724,(R (R Z5020 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1592 93),Z6382,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2527 49),Z3465⟩,⟨⟨Z1029,Z5410,Z1029,Z1029⟩,⟨Z1925,Z6654,Z1925,Z1925⟩,Z2773,Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4823 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z5956,Z1309,Z1309⟩,⟨Z2205,(R Z7033 u64 64),Z2205,Z2205⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z4966 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6152,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2360 109),(R Z7689 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z5045 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R Z1735 u33 33),Z6510,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2574,Z3581⟩,⟨⟨(R u24 Z1107 24),Z5464,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1974 u104 104),(R Z6688 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2802,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z5477,Z1127,Z1127⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6710 u64 64),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u14 Z255 14),(R (R Z4856 u60 60) u124 124),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1321,Z5974,Z1321,Z1321⟩,⟨Z2219,(R Z7087 u104 104),Z2219,Z2219⟩,Z3016⟩,⟨⟨(R u65 Z447 65),(R (R Z4972 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z6190,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z7712,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨Z883,(R (R Z5050 u12 12) u76 76),Z883,Z883⟩,⟨Z1751,Z6520,Z1751,Z1751⟩,Z2647,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,Z5588,Z1164,Z1164⟩,⟨(R Z2054 u39 39),Z6800,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2846⟩,⟨⟨(R Z294 u78 78),(R (R Z4901 u60 60) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1352,Z6018,Z1352,Z1352⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7207 u104 104),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z510 u78 78),(R (R Z4989 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6238,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7802 u64 64) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩,⟨⟨(R Z930 u81 81),Z5314,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1830,Z6562,Z1830,Z1830⟩,(R u49 Z2682 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4741 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1211 24),(R (R Z5702 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2151,(R (R Z6862 u64 64) u104 104),Z2151,Z2151⟩,Z2893⟩,⟨⟨(R u103 Z330 103),(R (R Z4936 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u83 Z1391 83),(R Z6072 u104 104),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2314 109),Z7390,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3206⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R (R Z5007 u12 12) u76 76),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1565 29),Z6358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),Z7844,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3424⟩,⟨⟨Z1004,Z5373,Z1004,Z1004⟩,⟨Z1859,(R (R Z6626 u64 64) u104 104),Z1859,Z1859⟩,Z2754,Z3733⟩⟩,⟨⟨⟨Z186,Z4795,Z186,Z186⟩,⟨Z1254,(R (R Z5814 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2181,Z6953,Z2181,Z2181⟩,(R Z2972 u60 60)⟩,⟨⟨(R u24 Z369 24),(R (R Z4954 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1437 u12 12) u60 60),Z6116,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2331 45),(R Z7541 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3293⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u24 Z1611 24),Z6392,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨Z1042,Z5422,Z1042,Z1042⟩,⟨Z1943,Z6664,Z1943,Z1943⟩,Z2778,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1139,Z5501,Z1139,Z1139⟩,⟨Z2041,Z6724,Z2041,Z2041⟩,(R u103 Z2821 103)⟩,⟨⟨Z263,Z4869,Z263,Z263⟩,⟨Z1328,Z5990,Z1328,Z1328⟩,⟨(R u99 Z2224 99),Z7118,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u14 Z465 14),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1492 93),(R Z6202 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R Z7741 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1756,(R Z6538 u104 104),Z1756,Z1756⟩,(R Z2652 u60 60),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1192 83),(R (R Z5614 u60 60) u124 124),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u45 Z2084 45),Z6832,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u24 Z2853 24)⟩,⟨⟨(R Z298 u78 78),(R (R Z4922 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R Z6026 u64 64),Z1356,Z1356⟩,⟨Z2269,(R Z7277 u64 64),Z2269,Z2269⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z525,(R (R Z4993 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6256,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2468 80),(R Z7808 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3372⟩,⟨⟨(R Z934 u81 81),Z5320,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R Z6602 u104 104),Z1834,Z1834⟩,(R u113 Z2714 113),Z3689⟩⟩,⟨⟨⟨Z147,(R (R Z4746 u12 12) u76 76),Z147,Z147⟩,⟨(R u24 Z1215 24),Z5770,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2166,Z6869,Z2166,Z2166⟩,(R u113 Z2927 113)⟩,⟨⟨Z340,(R (R Z4940 u12 12) u76 76),Z340,Z340⟩,⟨(R u83 Z1400 83),Z6080,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2318 109),Z7512,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5011 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R Z6370 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2515 113),Z3452⟩,⟨⟨Z1009,Z5383,Z1009,Z1009⟩,⟨(R (R Z1894 u33 33) u39 39),Z6634,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2763,Z3758⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4803,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨(R u93 Z1286 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R Z6991 u64 64),Z2185,Z2185⟩,Z2989⟩,⟨⟨(R u80 Z381 80),(R (R Z4959 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1441,(R Z6138 u104 104),Z1441,Z1441⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7545 u64 64) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3300⟩,⟨⟨(R u80 Z759 80),(R (R Z5038 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1648 80),(R Z6400 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u113 Z2552 113),Z3546⟩,⟨⟨(R u93 Z1077 93),Z5439,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6674,Z1957,Z1957⟩,Z2782,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),Z5517,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2046,(R Z6740 u104 104),Z2046,Z2046⟩,Z2828⟩,⟨⟨Z270,(R (R Z4886 u60 60) u124 124),Z270,Z270⟩,⟨Z1342,Z6002,Z1342,Z1342⟩,⟨(R u99 Z2233 99),Z7135,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3041⟩,⟨⟨(R u14 Z478 14),(R (R Z4980 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z6212,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z7748,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3328⟩,⟨⟨Z922,Z5218,Z922,Z922⟩,⟨(R Z1760 u97 97),Z6546,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2667,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),(R (R Z5635 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),(R Z6840 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2868⟩,⟨⟨Z314,(R (R Z4926 u12 12) u76 76),Z314,Z314⟩,⟨Z1360,Z6038,Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7312 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3183⟩,⟨⟨(R Z535 u12 12),(R (R Z4998 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1531 93),Z6272,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),Z7818,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3384⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5329,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1838,(R Z6610 u104 104),Z1838,Z1838⟩,Z2734,Z3696⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4750 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1219 24),Z5785,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2173,(R Z6893 u104 104),Z2173,Z2173⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z347 u67 67),(R (R Z4946 u12 12) u76 76),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u83 Z1406 83),Z6088,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2322 109),Z7518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5017 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z6376,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2524 49),Z3458⟩,⟨⟨(R u83 Z1023 83),Z5401,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6644,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2770,Z3762⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4809,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),Z5871,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R (R Z7015 u64 64) u104 104),Z2189,Z2189⟩,(R Z2993 u124 124)⟩,⟨⟨Z406,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),Z406,Z406⟩,⟨(R (R Z1463 u76 76) u124 124),Z6146,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2356 109),(R Z7556 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3310⟩,⟨⟨(R u80 Z813 80),(R (R Z5042 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1723,(R Z6504 u104 104),Z1723,Z1723⟩,(R u113 Z2556 113),Z3559⟩,⟨⟨Z1095,(R (R Z5451 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1971 u104 104),Z6682,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2786,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),Z5555,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,(R Z6756 u104 104),Z2050,Z2050⟩,Z2840⟩,⟨⟨Z285,(R (R Z4895 u60 60) u124 124),Z285,Z285⟩,⟨Z1347,Z6010,Z1347,Z1347⟩,⟨Z2243,(R Z7149 u104 104),Z2243,Z2243⟩,(R (R Z3049 u115 115) u124 124)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4985 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z6224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7761,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3339⟩,⟨⟨Z926,(R (R Z5282 u60 60) u124 124),Z926,Z926⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6554,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R (R Z2676 u115 115) u124 124),Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4737 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),(R (R Z5660 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2133 u97 97),(R Z6856 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z324 u39 39),(R (R Z4931 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1370,Z6060,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z7370 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3198⟩,⟨⟨Z551,(R (R Z5002 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1554 29),Z6284,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z7832 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3395⟩,⟨⟨(R u24 Z1000 24),Z5345,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1852 99),(R Z6618 u104 104),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2749,Z3726⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4786,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1224 24),Z5800,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2177,Z6948,Z2177,Z2177⟩,Z2965⟩,⟨⟨(R u24 Z359 24),(R (R Z4950 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1418,(R Z6098 u64 64),Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z7525,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5022 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z6384,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨Z1030,(R (R Z5412 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1934,Z6656,Z1934,Z1934⟩,Z2774,Z3767⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4824,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z5958,Z1310,Z1310⟩,⟨(R Z2210 u35 35),Z7039,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2997⟩,⟨⟨(R u65 Z434 65),(R (R Z4967 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z6160,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z7690,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3314⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5046 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1736 u33 33),Z6512,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2576 49),Z3582⟩,⟨⟨(R u24 Z1108 24),Z5466,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,Z2805,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R Z5478 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6712 u64 64),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2815⟩,⟨⟨(R u14 Z256 14),Z4859,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1322,Z5976,Z1322,Z1322⟩,⟨(R u99 Z2220 99),Z7088,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3018⟩,⟨⟨(R u65 Z452 65),(R (R Z4973 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),Z6192,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z7713,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩,⟨⟨(R Z904 u17 17),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1752,Z6524,Z1752,Z1752⟩,(R Z2649 u60 60),Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1186 83),Z5591,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z2055 u39 39),Z6801,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z295 u78 78),(R (R Z4902 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,Z6020,Z1353,Z1353⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7240 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4990 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z6240,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7803 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3355⟩,⟨⟨(R Z931 u81 81),Z5316,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1831,Z6564,Z1831,Z1831⟩,(R u49 Z2693 49),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4742 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1212 24),Z5713,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2152,Z6863,Z2152,Z2152⟩,(R u49 Z2895 49)⟩,⟨⟨Z334,(R (R Z4937 u12 12) u76 76),Z334,Z334⟩,⟨(R u83 Z1394 83),Z6074,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2315 109),(R Z7394 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3207⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R (R Z5008 u12 12) u76 76),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1566 29),Z6360,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7846,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3427⟩,⟨⟨(R u24 Z1006 24),Z5375,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1864,(R (R Z6628 u64 64) u104 104),Z1864,Z1864⟩,Z2755,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4800,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6955,Z2182,Z2182⟩,Z2978⟩,⟨⟨(R u24 Z372 24),(R (R Z4955 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1438 u12 12) u60 60),Z6128,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2332 45),(R Z7542 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3294⟩,⟨⟨(R u80 Z756 80),(R (R Z5027 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6394,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨(R u29 Z1044 29),Z5427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6666,Z1948,Z1948⟩,Z2779,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3850,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1140,(R (R Z5503 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2042,(R Z6730 u64 64),Z2042,Z2042⟩,Z2822⟩,⟨⟨(R u14 Z264 14),Z4870,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1335,Z5992,Z1335,Z1335⟩,⟨(R u99 Z2229 99),(R Z7120 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u14 Z466 14),(R (R Z4977 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),(R Z6204 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R Z7742 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3324⟩,⟨⟨(R Z908 u17 17),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1757,(R Z6540 u104 104),Z1757,Z1757⟩,(R Z2653 u60 60),Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1193 83),Z5621,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2107 u33 33),Z6833,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z299 u78 78),(R (R Z4923 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R Z6028 u64 64),Z1357,Z1357⟩,⟨Z2270,Z7285,Z2270,Z2270⟩,Z3158⟩,⟨⟨Z530,(R (R Z4995 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1527 93),(R Z6262 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),(R Z7810 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3373⟩,⟨⟨(R u83 Z967 83),Z5322,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1835,(R Z6604 u104 104),Z1835,Z1835⟩,(R u113 Z2719 113),Z3690⟩⟩,⟨⟨⟨Z148,(R (R Z4747 u12 12) u76 76),Z148,Z148⟩,⟨(R u24 Z1216 24),(R (R Z5771 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2170,(R Z6873 u64 64),Z2170,Z2170⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4941 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u83 Z1401 83),Z6082,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u109 Z2319 109),(R Z7514 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5012 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6371 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3454⟩,⟨⟨(R u83 Z1017 83),Z5386,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6636,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2764,Z3759⟩⟩,⟨⟨⟨Z194,Z4804,Z194,Z194⟩,⟨(R u93 Z1287 93),Z5864,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,Z6994,Z2186,Z2186⟩,Z2990⟩,⟨⟨(R u80 Z384 80),(R (R Z4960 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1444,(R Z6140 u104 104),Z1444,Z1444⟩,⟨(R u45 Z2337 45),Z7546,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3304⟩,⟨⟨Z776,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),Z776,Z776⟩,⟨(R u80 Z1651 80),Z6494,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2553 113),Z3547⟩,⟨⟨(R u93 Z1082 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z6676,Z1967,Z1967⟩,Z2783,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3856,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z1144 u88 88),Z5538,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,Z6741,Z2047,Z2047⟩,(R u103 Z2829 103)⟩,⟨⟨Z276,Z4888,Z276,Z276⟩,⟨Z1343,Z6004,Z1343,Z1343⟩,⟨(R u99 Z2235 99),(R Z7145 u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3044⟩,⟨⟨(R Z483 u12 12),(R (R Z4981 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),Z6214,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7749,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3331⟩,⟨⟨Z923,(R (R Z5232 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1761 u97 97),Z6548,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2670,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4734 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1204 24),Z5648,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),Z6841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2871⟩,⟨⟨Z317,(R (R Z4927 u12 12) u76 76),Z317,Z317⟩,⟨Z1363,Z6046,Z1363,Z1363⟩,⟨(R (R Z2292 u76 76) u124 124),Z7313,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3195⟩,⟨⟨(R Z536 u12 12),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z6274,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2480 80),(R Z7822 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3385⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5336,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u99 Z1846 99),(R Z6612 u104 104),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2742,Z3697⟩⟩,⟨⟨⟨Z164,(R (R Z4781 u60 60) u124 124),Z164,Z164⟩,⟨(R u24 Z1220 24),(R (R Z5786 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2174,(R Z6900 u64 64),Z2174,Z2174⟩,Z2942⟩,⟨⟨Z353,(R (R Z4947 u12 12) u76 76),Z353,Z353⟩,⟨Z1409,Z6090,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z7521 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3244⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z6378,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2525 49),Z3460⟩,⟨⟨(R u83 Z1024 83),Z5408,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6650 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2771,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4810 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u81 81),Z5879,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2192,Z7017,Z2192,Z2192⟩,(R Z2994 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4964 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6148,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),Z7559,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u80 Z823 80),(R (R Z5043 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1733 u33 33),Z6506,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2557 113),Z3566⟩,⟨⟨(R u24 Z1096 24),Z5453,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1972 u104 104),Z6683,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2787,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5576,Z1148,Z1148⟩,⟨(R Z2051 u39 39),(R Z6778 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2841⟩,⟨⟨Z286,Z4896,Z286,Z286⟩,⟨Z1348,Z6012,Z1348,Z1348⟩,⟨Z2247,(R (R Z7151 u64 64) u104 104),Z2247,Z2247⟩,(R (R Z3050 u115 115) u124 124)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4986 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z6226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7797 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3341⟩,⟨⟨Z927,Z5302,Z927,Z927⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6556,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R Z2677 u115 115),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4738 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1208 24),Z5668,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2136,(R Z6857 u104 104),Z2136,Z2136⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R Z325 u39 39),(R (R Z4933 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1381 u19 19),Z6062,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u45 Z2303 45),(R (R Z7376 u64 64) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3199⟩,⟨⟨Z554,(R (R Z5003 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1555 29),Z6286,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z7833,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3413⟩,⟨⟨(R u24 Z1001 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 Z1853 99),(R Z6620 u104 104),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2750,Z3729⟩⟩,⟨⟨⟨Z179,Z4788,Z179,Z179⟩,⟨(R u24 Z1225 24),Z5801,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2178,Z6949,Z2178,Z2178⟩,(R Z2967 u60 60)⟩,⟨⟨Z360,(R (R Z4951 u12 12) u76 76),Z360,Z360⟩,⟨Z1424,(R Z6100 u64 64),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z7527,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3261⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5023 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z6386,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2529 49),Z3489⟩,⟨⟨Z1031,Z5417,Z1031,Z1031⟩,⟨Z1936,Z6658,Z1936,Z1936⟩,Z2775,Z3769⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4835 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,Z5960,Z1311,Z1311⟩,⟨(R Z2211 u35 35),(R Z7045 u104 104),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4968 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z6162,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z7696 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5047 u12 12) u76 76),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1737 u33 33),Z6514,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2577 49),Z3585⟩,⟨⟨(R u24 Z1111 24),Z5469,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1976 u104 104),Z6694,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2810 u39 39),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,Z5493,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6713,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u14 Z261 14),Z4864,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,Z5986,Z1323,Z1323⟩,⟨Z2222,Z7089,Z2222,Z2222⟩,(R Z3020 u60 60)⟩,⟨⟨Z455,(R (R Z4974 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1490 93),Z6194,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z7717 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩,⟨⟨(R Z905 u17 17),(R (R Z5052 u12 12) u76 76),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1753,(R Z6530 u64 64),Z1753,Z1753⟩,(R Z2650 u60 60),Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1187 83),(R (R Z5595 u60 60) u124 124),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2056,(R Z6805 u64 64),Z2056,Z2056⟩,(R u24 Z2850 24)⟩,⟨⟨Z296,Z4903,Z296,Z296⟩,⟨Z1354,Z6022,Z1354,Z1354⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7265 u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z512,(R (R Z4991 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6252,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7804 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R Z932 u81 81),Z5317,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1832,(R Z6566 u64 64),Z1832,Z1832⟩,(R u113 Z2708 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4744 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1213 24),Z5757,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2156,Z6864,Z2156,Z2156⟩,(R u49 Z2901 49)⟩,⟨⟨(R u103 Z335 103),(R (R Z4938 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u83 Z1395 83),Z6076,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u109 Z2316 109),(R Z7396 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3208⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1567 29),Z6362,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z7848 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3430⟩,⟨⟨(R u24 Z1007 24),Z5378,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1870 u104 104),Z6630,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2757,Z3737⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4801,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1278 u17 17),Z5852,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2183,Z6957,Z2183,Z2183⟩,Z2979⟩,⟨⟨(R Z375 u16 16),(R (R Z4956 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1439 u12 12) u60 60),Z6130,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7543 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3298⟩,⟨⟨(R u80 Z757 80),(R (R Z5028 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1642 80),Z6396,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2550 113),Z3528⟩,⟨⟨(R u93 Z1070 93),Z5434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R Z6670 u64 64),Z1949,Z1949⟩,Z2780,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,(R (R Z5506 u60 60) u124 124),Z1141,Z1141⟩,⟨Z2044,Z6731,Z2044,Z2044⟩,(R u103 Z2823 103)⟩,⟨⟨(R u14 Z265 14),Z4872,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1336,(R Z5998 u104 104),Z1336,Z1336⟩,⟨(R u99 Z2230 99),Z7121,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3037⟩,⟨⟨(R u14 Z476 14),(R (R Z4978 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1494 93),Z6206,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R Z7746 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3326⟩,⟨⟨Z920,(R (R Z5056 u12 12) u76 76),Z920,Z920⟩,⟨Z1758,Z6542,Z1758,Z1758⟩,(R Z2654 u60 60),Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R (R Z5622 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6834,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u24 Z2859 24)⟩,⟨⟨Z300,(R (R Z4924 u12 12) u76 76),Z300,Z300⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨Z2273,(R Z7291 u64 64),Z2273,Z2273⟩,(R Z3181 u64 64)⟩,⟨⟨Z531,(R (R Z4996 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1528 93),(R Z6264 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R (R Z7811 u64 64) u104 104),Z2473,Z2473⟩,Z3375⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5323,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1836,(R Z6606 u104 104),Z1836,Z1836⟩,(R u113 Z2720 113),Z3691⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),Z160,Z160⟩,⟨(R u24 Z1217 24),(R (R Z5783 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2171,Z6876,Z2171,Z2171⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z342 103),(R (R Z4942 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u83 Z1403 83),Z6084,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2320 109),Z7516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5014 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6372 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2522,Z3455⟩,⟨⟨(R u83 Z1018 83),(R (R Z5387 u60 60) u124 124),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u109 Z1905 109),Z6638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2768,Z3760⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4806,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R Z7009 u104 104),Z2187,Z2187⟩,Z2991⟩,⟨⟨(R u80 Z390 80),(R (R Z4961 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1450,Z6142,Z1450,Z1450⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7552,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3305⟩,⟨⟨(R u80 Z811 80),(R (R Z5040 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1654 u88 88),Z6496,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2554 113),Z3550⟩,⟨⟨(R u93 Z1083 93),Z5441,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,Z2784,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨(R Z1145 u88 88),Z5544,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,Z6742,Z2048,Z2048⟩,(R u103 Z2833 103)⟩,⟨⟨Z277,Z4890,Z277,Z277⟩,⟨Z1344,Z6006,Z1344,Z1344⟩,⟨Z2238,(R Z7146 u104 104),Z2238,Z2238⟩,(R (R Z3046 u115 115) u124 124)⟩,⟨⟨Z495,(R (R Z4982 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1499 93),Z6218,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R Z7753 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨(R Z1762 u97 97),Z6550,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2673,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4735 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1205 24),(R (R Z5651 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),Z6842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2877⟩,⟨⟨(R Z322 u39 39),(R (R Z4928 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1364,Z6048,Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u124 124),Z7356,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3196⟩,⟨⟨(R Z537 u12 12),(R (R Z5000 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),Z6276,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),Z7825,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3386⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5341,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u99 Z1847 99),(R Z6614 u104 104),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2743,Z3716⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4782,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1221 24),(R (R Z5787 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2175,Z6903,Z2175,Z2175⟩,Z2946⟩,⟨⟨Z354,(R (R Z4948 u12 12) u76 76),Z354,Z354⟩,⟨Z1413,Z6092,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z7523 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3258⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5019 u12 12) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z6380,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2526 49),Z3462⟩,⟨⟨(R u83 Z1025 83),(R (R Z5409 u60 60) u124 124),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1924,(R Z6652 u64 64),Z1924,Z1924⟩,Z2772,Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4815,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨Z2199,Z7029,Z2199,Z2199⟩,(R Z2995 u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4965 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6150,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2358 109),Z7562,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1734 u33 33),Z6508,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R u24 Z1106 24),Z5460,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1973 u104 104),Z6684,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2796,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1152 24),Z5577,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2052 u39 39),Z6795,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2843⟩,⟨⟨Z289,(R (R Z4898 u60 60) u124 124),Z289,Z289⟩,⟨Z1349,Z6014,Z1349,Z1349⟩,⟨Z2253,(R Z7157 u64 64),Z2253,Z2253⟩,(R Z3051 u115 115)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4987 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6230 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2424 109),(R Z7798 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨Z928,(R (R Z5310 u60 60) u124 124),Z928,Z928⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,(R (R Z2678 u115 115) u124 124),Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4739 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1209 24),(R (R Z5669 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2146,(R Z6858 u104 104),Z2146,Z2146⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z326 u39 39),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1382 u19 19),Z6064,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7382 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3202⟩,⟨⟨Z557,(R (R Z5005 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1556 29),(R Z6290 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),Z7835,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3417⟩,⟨⟨(R u24 Z1002 24),Z5350,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 Z1854 99),(R Z6622 u104 104),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2751,Z3730⟩⟩,⟨⟨⟨Z180,Z4789,Z180,Z180⟩,⟨(R u24 Z1226 24),(R (R Z5811 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2179,(R Z6951 u104 104),Z2179,Z2179⟩,(R Z2969 u60 60)⟩,⟨⟨(R u24 Z363 24),(R (R Z4952 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1434 u12 12),Z6106,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2329,(R Z7539 u104 104),Z2329,Z2329⟩,Z3263⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5024 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z6388,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2530 49),Z3491⟩,⟨⟨Z1035,Z5418,Z1035,Z1035⟩,⟨Z1937,Z6660,Z1937,Z1937⟩,Z2776,Z3771⟩⟩,⟨⟨⟨Z244,Z4837,Z244,Z244⟩,⟨Z1317,Z5962,Z1317,Z1317⟩,⟨(R u99 Z2217 99),Z7084,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2999⟩,⟨⟨(R u65 Z441 65),(R (R Z4969 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z6178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u78 78),(R Z7705 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1749,Z6516,Z1749,Z1749⟩,(R u49 Z2586 49),Z3586⟩,⟨⟨Z1114,(R (R Z5470 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6698 u64 64),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R Z2811 u39 39),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32909 ok32909)
