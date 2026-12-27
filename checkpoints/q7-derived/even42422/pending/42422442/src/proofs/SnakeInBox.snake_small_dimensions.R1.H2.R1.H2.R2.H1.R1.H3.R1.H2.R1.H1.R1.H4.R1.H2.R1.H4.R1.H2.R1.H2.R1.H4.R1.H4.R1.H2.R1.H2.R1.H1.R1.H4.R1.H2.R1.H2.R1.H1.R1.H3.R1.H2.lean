import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 1098986073030033476) (lf 57349)) (node (lf 121506572181645) (lf 864790088797028387) (lf 121506572181645) (lf 121506572181645)) (node (lf 100617327796375) (lf 6715398563727063498796) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 114359141662740) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13356032135) (lf 3375425) (lf 1044942872669519940) (lf 13356032135)) (node (lf 127005338427527) (lf 6346382602065745772560) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559213) (lf 7822338320538517733428) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 130853696094230) (lf 942181) (lf 942181))) (node (node (lf 95118293049477) (lf 3195253) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 963856092365504540) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8412634141899923931268) (lf 74772696530952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1044943972181000224) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 116558433779779) (lf 86321931657363) (lf 86321931657363)) (node (lf 7717969971) (lf 7084324429206577840156) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 738667307118886924) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 130855843692580) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3162391) (lf 15973351512) (lf 1204363)) (node (lf 53330676293649) (lf 954870335600754742) (lf 53330676293649) (lf 53330676293649)) (node (lf 1405158271937331240) (lf 8264961094718503436332) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1549291054346977352) (lf 792724803814735892) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 110510650499205) (lf 3293511) (lf 130855171981382) (lf 110510650499205)) (node (lf 57727112224777) (lf 6641602564839673528336) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 7896161326730020814902) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 891802890870751264) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3441023) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 954857689203769388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 7305658325498614562824) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1108013059601661984) (lf 7315693613) (lf 7315693613))) (node (node (lf 6641530511650192507012) (lf 878301993364799516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 7527082315773431414812) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 1153011673955860492) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577896633) (lf 882802295128490022) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 936856486981173304) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1008911876090232867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12416622761) (lf 7084369475098456277038) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 7305739396888977145876) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3211609) (lf 140753864622196) (lf 9597722763)) (node (lf 101716168319113) (lf 7527082309176361648144) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 8265105227498765598796) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 130853024088096) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059469) (lf 900809545336029200) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015240155279) (lf 963869286505037876) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147913) (lf 1153022668803866632) (lf 128106595147913) (lf 128106595147913)) (node (lf 24696946792) (lf 882802294994272292) (lf 24696946792) (lf 24696946792))) (node (node (lf 12282175639) (lf 783718705078321192) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 8265042150715703230492) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 140751448145932) (lf 14430134419) (lf 14430134419)) (node (lf 140753864851676) (lf 9002893904764476096550) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 1071986466035171384) (lf 4764803079)) (node (lf 30239724216359) (lf 1008923975214694486) (lf 30239724216359) (lf 30239724216359)) (node (lf 11584834534455200006170) (lf 7896161322331974303790) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 96767089836054) (lf 1843423) (lf 1843423))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 630578720528236552) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 114361557778464) (lf 6912794663) (lf 6912794663))) (node (node (lf 82814444134824463330082835) (lf 107213927677996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783057) (lf 963882480644571212) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053954476615417994) (lf 1044949471886901256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1675403390463279156) (lf 9076626836764408348708) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84122707067016) (lf 864785697394393132) (lf 84122707067016) (lf 84122707067016)) (node (lf 65424767508519) (lf 8264961092519480180776) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 828759097989333006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 140753461624870) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 108863463030854) (lf 548871)) (node (lf 120958896808076) (lf 918841538447507508) (lf 120958896808076) (lf 120958896808076)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 130851816079380) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740061023700435124228) (lf 3522881) (lf 1107993268392230980) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 7084252365015470014480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058205) (lf 8265096207105371308084) (lf 12685058205) (lf 12685058205)) (node (lf 942187) (lf 1153022669743390742) (lf 942187) (lf 942187))) (node (node (lf 6346382602072256233604) (lf 3162487) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 819747501359153192) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839069255) (lf 1107960283042938888) (lf 5839069255) (lf 5839069255)) (node (lf 15638012073) (lf 13959364640) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525670547) (lf 123155503644707) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 8264916049926136627228) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 891789696731185164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896983) (lf 1044925280483475492) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1099005864239333480) (lf 1597587)) (node (lf 319523) (lf 900825489529700416) (lf 319523) (lf 319523)) (node (lf 101717107974297) (lf 7896071249239915102252) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1071947980711706644) (lf 680011) (lf 680011))) (node (node (lf 92919001391241) (lf 3490125) (lf 1153049061244076102) (lf 92919001391241)) (node (lf 101716168335525) (lf 7895981161854204739600) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564855) (lf 7822320312737077985344) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1062939679260966944) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 89620399390736) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 819750799894036526) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745223) (lf 828759097586679816) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 135255903092768) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 900809546141335580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 114361021595660) (lf 123159329734800) (lf 123159329734800)) (node (lf 17248985321) (lf 1044931881714122790) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 936857586492817464) (lf 13221568645)) (node (lf 99517145063557) (lf 954873085252239432) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953526425) (lf 7896026214343152943150) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 1153022669609173012) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 3359067) (lf 140753326932056) (lf 13624270987)) (node (lf 128105521225897) (lf 7084369458605781860368) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545776) (lf 11811422235) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 107763951239200) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316510998665) (lf 963849490866397200) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384938639) (lf 954863186761908278) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 8560172030501967134728) (lf 128107132035209) (lf 128107132035209)) (node (lf 3014760) (lf 1044931881579905060) (lf 3014760) (lf 3014760))) (node (node (lf 118209782161559) (lf 864783491928686632) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859460757) (lf 7896161312436369653788) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610195) (lf 1099009160358297612) (lf 64327403610195) (lf 64327403610195)) (node (lf 134156258083004) (lf 1071965574105972774) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 140753461772344) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 756688309945958416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564851) (lf 7527091336166825705524) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098144) (lf 130851950297110) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 86321394720907) (lf 3178857) (lf 86321394720907) (lf 86321394720907)) (node (lf 15771984011) (lf 7896161305839299887120) (lf 15771984011) (lf 15771984011)) (node (lf 46734412128261) (lf 666607513789169672) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 130854232195104) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 98966247596084) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 1008923974476496982) (lf 106114751733905) (lf 106114751733905)) (node (lf 12249052438445024641036) (lf 1044909887320686600) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1675403389523623988) (lf 882795692824231972) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 101165338624136) (lf 1008900885470511148) (lf 101165338624136) (lf 101165338624136)) (node (lf 65424633159703) (lf 7896071247040891846696) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1153022669206519822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 101166881636408) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1107994371796418630) (lf 1138821)) (node (lf 12751913102) (lf 963869282075697204) (lf 12751913102) (lf 12751913102)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 792723704303091732) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9740205152083120300038) (lf 3227973) (lf 1153051260133146692) (lf 9740205152083120300038)) (node (lf 31338833174565) (lf 7895909104260166680592) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548445) (lf 7822284278442500816950) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 140751448227862) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3342711) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 954855490180513832) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 7305649318299359805448) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 135253889826848) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 756694358065217564) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1062926485121400844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880279) (lf 1107975676206186532) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 140753327489132) (lf 1409359877)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 12953526455) (lf 7896161321232462676012) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 882802293920530452) (lf 1810643) (lf 1810643))) (node (node (lf 6198790635083801870468) (lf 3490127) (lf 129756331606104) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 7084333429808762830864) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208975238779568160) (lf 7896125303430559924288) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 140748494503968) (lf 7047258181) (lf 7047258181))) (node (node (lf 18143082831885) (lf 878287698908119056) (lf 18143082831885) (lf 18143082831885)) (node (lf 1360112928808026126) (lf 954858788715397166) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 48933166948361) (lf 1044931879700856840) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 792724804888477732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1252030384766599174) (lf 954848888547205148) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 93091568025196665124454420) (lf 7896026204447548293148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1071957875779633164) (lf 5839167571) (lf 5839167571)) (node (lf 140753999134904) (lf 140749300875302) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 9076689898154307928120) (lf 11074183301)) (node (lf 125905692565637) (lf 954875276826345539) (lf 125905692565637) (lf 125905692565637)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 140747421188116) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217674763) (lf 3490139) (lf 1108016366055506028) (lf 42334217674763)) (node (lf 8560118009301034123428) (lf 8264961079325340647440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620096901296) (lf 15973351451) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547813) (lf 127555160834080) (lf 16443547813) (lf 16443547813))) (node (node (lf 792713258540826760) (lf 1008913528579162128) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 918839887301017664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044945627757707400) (lf 936857583271591944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13651122103080490516530) (lf 1107982276363206692) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14429642887) (lf 963862690173468712) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 7379472340983537303592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 96766552965134) (lf 48933972254741) (lf 48933972254741)) (node (lf 3129406) (lf 140751448358950) (lf 3129406) (lf 3129406)))) (node (node (node (lf 10134560903) (lf 3309881) (lf 891820484265033796) (lf 10134560903)) (node (lf 100617059377319) (lf 819738704729260048) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548349) (lf 7527136372163099492404) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 936838892513165334) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403964965) (lf 774704908015599644) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 9002677715489687502856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 114362363183136) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 105564056256576) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 7084306414808068325404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 140746615881736) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662517) (lf 891802892078989348) (lf 16443662517) (lf 16443662517))) (node (node (lf 18143888187405) (lf 864786796906020910) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104703966975552176150) (lf 7896107275837910876200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 792716007721582612) (lf 65426915254343) (lf 65426915254343)) (node (lf 3482023) (lf 1107986675215024184) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 15973613744) (lf 1138823)) (node (lf 122058542596238) (lf 1008913530995081268) (lf 122058542596238) (lf 122058542596238)) (node (lf 31339772813353) (lf 7084369473998944649260) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 8707601874500905631764) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 92919001325703) (lf 3162439) (lf 1044949476047650886) (lf 92919001325703)) (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 532543) (lf 8265042165009354391606) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 747687700647411744) (lf 1990887) (lf 1990887))) (node (node (lf 3154239499) (lf 3416479) (lf 3154239499) (lf 3154239499)) (node (lf 130303739076749) (lf 810742501127651372) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 9076536749378697986056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742797) (lf 134148203937824) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 8264925057125391384604) (lf 29140480991253) (lf 29140480991253)) (node (lf 22414966798) (lf 140746883858444) (lf 22414966798) (lf 22414966798)) (node (lf 16577650871) (lf 1099009161968910372) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 1108019660563857524) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 963875879145439267) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288703145) (lf 7379508373079091216430) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 130853696077844) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3408215) (lf 140753059315816) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 8264925050528321617936) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047669792) (lf 8265105220901695832128) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693605) (lf 891803990382395424) (lf 7315693605) (lf 7315693605))) (node (node (lf 1224996691971784716) (lf 819744752043212816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 97318524510351) (lf 864790094702706740) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 7231952413996934955016) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407344877742) (lf 747687704002871332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573477) (lf 7822284264148849655836) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 114358605250572) (lf 14430150867) (lf 14430150867)) (node (lf 17248985325) (lf 9076626837863919976486) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1105927) (lf 3359023) (lf 130854232457272) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516139) (lf 7896107279136445759534) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 140753461477396) (lf 1810637) (lf 1810637))) (node (node (lf 42334217707533) (lf 3408225) (lf 1108019664724607092) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 7896071233846752313360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 680003) (lf 17180590107) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 135251742343200) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256136) (lf 92369916723240) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 954873082366558280) (lf 106114751783085) (lf 106114751783085)) (node (lf 630859) (lf 9002902895471056437256) (lf 630859) (lf 630859)) (node (lf 16309182643) (lf 936849888569131044) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 8264925063722461151272) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 130851413426190) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248821441) (lf 140748629147686) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 114362363347012) (lf 11208351879)) (node (lf 127005875314855) (lf 954846693550620688) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074925) (lf 7527172400960118521908) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7305658333195195957270) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316684945203691532) (lf 864776900563173404) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 125908377247941) (lf 747672307484590088) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1098986069003108384) (lf 1908841) (lf 1908841))) (node (node (lf 10182981046450943836164) (lf 112161126023244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 8264898035527627112476) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 140753461379080) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007221) (lf 1153030367264423972) (lf 2007221) (lf 2007221))) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091751) (lf 7896161319033439420456) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 96766955618324) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 107763951403076) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 1107993272284790852) (lf 155653)) (node (lf 103364630315148) (lf 864790095440904244) (lf 103364630315148) (lf 103364630315148)) (node (lf 135801968418967) (lf 7084333445201925619756) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 81369766297620) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1122313) (lf 3408193) (lf 1062957271447437380) (lf 1122313)) (node (lf 127005875298439) (lf 6420169578360718196752) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559197) (lf 7896125296833490157620) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 1107982275423682582) (lf 827459) (lf 827459))) (node (node (lf 112710479093893) (lf 3277173) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1008892088639291420) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 1044909887320227848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 130855171833888) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 116561320018004) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 747674506507845644) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443416757) (lf 1098992669294493732) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335435) (lf 3277079) (lf 134152230699096) (lf 1335435)) (node (lf 1297071879269613584) (lf 1008906383028650038) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1405158271937314856) (lf 7379562415175108132908) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1549291054346960968) (lf 6789149498030877360148) (lf 1549291054346960968) (lf 1549291054346960968))) (node (node (lf 92919001325701) (lf 3342663) (lf 1098987168514900038) (lf 92919001325701)) (node (lf 57728185999369) (lf 7084324422609508073488) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575599) (lf 8265096208204882935862) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 114360215437344) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 963864888458526764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 747672310840082440) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 130857722282016) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 864780749122306076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 7822230220953321111580) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 792724803277864972) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001705) (lf 891809494383247398) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 882806687940509752) (lf 9463472261)) (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12416622745) (lf 7379517380278345973806) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1071957876316504084) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3277145) (lf 140753998839926) (lf 11476770955)) (node (lf 128105521160357) (lf 7822230214356251344912) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728433) (lf 130851010732040) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443580645) (lf 1098969576328445984) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015049) (lf 900799095143686160) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 1008905282778824756) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035269) (lf 7305793433487435923464) (lf 128107132035269) (lf 128107132035269)) (node (lf 24696946792) (lf 891809494249029668) (lf 24696946792) (lf 24696946792))) (node (node (lf 14429659287) (lf 810740302842593320) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025317) (lf 7822338307344378200092) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 140746884317196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753864851644) (lf 1153029267886997542) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 9076861034940148318264) (lf 1543626759)) (node (lf 30239321546759) (lf 1008923970718318659) (lf 30239321546759) (lf 30239321546759)) (node (lf 1564861) (lf 8265096203806836424750) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 891795194289324054) (lf 1827031) (lf 1827031))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 7822338300747308433424) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 9076428662987640897544) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 101160975794208) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 95668451606574) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 1008918476918358092) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679437) (lf 130855843463176) (lf 1679437) (lf 1679437)) (node (lf 1675403390463148084) (lf 1153022670682914852) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 101165338640532) (lf 864785690951942188) (lf 101165338640532) (lf 101165338640532)) (node (lf 65424767508503) (lf 7379562412976084877352) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 1107982274886811662) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 882806693846089784) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 1044943977013116998) (lf 155659)) (node (lf 990895282651824268) (lf 954862087988478004) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1098959680723746836) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 140750642413636) (lf 9740205138888510980100)) (node (lf 8486322021408760414342) (lf 7379400270195359711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548469) (lf 8265105214304626065460) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 1153029266813255702) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 864783497632940072) (lf 130303739125901) (lf 130303739125901)) (node (lf 6912925767) (lf 140746615422984) (lf 6912925767) (lf 6912925767)) (node (lf 1049465172316979368) (lf 127557308317728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283283) (lf 123156242301024) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 114358604791820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896951) (lf 1062939679261392932) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 140753059053672) (lf 7158066364012550996100)) (node (lf 1351843) (lf 900825483422752832) (lf 1351843) (lf 1351843)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 9002758786880050085908) (lf 614427) (lf 614427))) (node (node (lf 110511187435657) (lf 3359055) (lf 9076861042636729712710) (lf 110511187435657)) (node (lf 92919941079177) (lf 8264916043329066860560) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564847) (lf 7896107289032050409536) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 130852889853984) (lf 1876069) (lf 1876069))) (node (node (lf 783705509597364358) (lf 83572547936272) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34637770711055) (lf 864786796167823406) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933166964745) (lf 882802293115224072) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 17181818912) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 7379517370382741323804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329702032) (lf 1044931879969292300) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248985273) (lf 130853696225318) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 891813887195267128) (lf 10000375941)) (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 12416524441) (lf 8264961095818015064110) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 1153029266679037972) (lf 15101305045) (lf 15101305045))) (node (node (lf 909820592747806859) (lf 3391835) (lf 1108019656671527000) (lf 909820592747806859)) (node (lf 128104984289417) (lf 7379517363785671557136) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231151800) (lf 15972171803) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 108863462883360) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697043081) (lf 963877532305375248) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 963870386016665654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747652) (lf 9002893888271801679880) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1990771) (lf 1062946280089419812) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 900812289283219496) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 6051198666989325418510) (lf 48933972369429) (lf 48933972369429)) (node (lf 3129462) (lf 9002902911963730853926) (lf 3129462) (lf 3129462)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 9076897063737167347768) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 774702708455473168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564843) (lf 7822239241346715402292) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098144) (lf 1107967979624333334) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 792714907404632072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1098979471933243424) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 107214464548916) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 6346436651858344083484) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12249124504285601153036) (lf 130851011231752) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007283) (lf 8707745998485074772004) (lf 2007283) (lf 2007283))) (node (node (lf 237595) (lf 1008900880973979692) (lf 237595) (lf 237595)) (node (lf 93694038668630720082395158) (lf 8265006128515753967656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 1107999867072856078) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 1044936280431722552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3424531) (lf 140750777352262) (lf 1204357)) (node (lf 14899396750) (lf 963877534721294388) (lf 14899396750) (lf 14899396750)) (node (lf 9076653868811560468630) (lf 7822230229749414133804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 7305649324896429572116) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 9740205152083120300036) (lf 3260741) (lf 1099009164116394052) (lf 9740205152083120300036)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 130851950755862) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915728511117) (lf 963862689435271208) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 936838891573641224) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 17181573152) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 7527055294175667142684) (lf 31339638579237) (lf 31339638579237)) (node (lf 5033746447) (lf 130851279208460) (lf 5033746447) (lf 5033746447)) (node (lf 16577880247) (lf 140748494929956) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3211553) (lf 134156391940212) (lf 2483101701)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 101717107875993) (lf 8265096202707324796972) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 891809493175287828) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 134154378182744) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 7527055287578597376016) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702584) (lf 8265060184905422045248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 96768163627040) (lf 7047258149) (lf 7047258149))) (node (node (lf 18143082831881) (lf 756694357259911184) (lf 18143082831881) (lf 18143082831881)) (node (lf 1360121175480811534) (lf 963865987970154542) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 57729259970569) (lf 1098975075229401096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 6789149506826970382372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1252047976952643590) (lf 954870333855924252) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101716973740197) (lf 8264961085922410414108) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 1153022669072302092) (lf 7718215763) (lf 7718215763)) (node (lf 135256306679992) (lf 7305739406784581795878) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3440941) (lf 1153030368606601272) (lf 13221666949)) (node (lf 125906229436549) (lf 954875284275494988) (lf 125906229436549) (lf 125906229436549)) (node (lf 499755) (lf 7896071250339426730030) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 9076861015148939018260) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740152582149) (lf 3539291) (lf 9076897092324469669996) (lf 24740152582149)) (node (lf 8560081976655523119240) (lf 7379562399781945344016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 565315) (lf 135251742343195) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 129754184122400) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 89620667891740) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 954868684320047168) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249747592) (lf 891787498916200456) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577896691) (lf 140749300858916) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 963877533915988008) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 7822194198753371848744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 828740400520101902) (lf 64327403610133) (lf 64327403610133)) (node (lf 25636552766) (lf 1044926379995103270) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 8560181070686570725444) (lf 11208302727)) (node (lf 96218610196615) (lf 864774701003046928) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575925) (lf 7822284277342989189172) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 738672808166719510) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552835723) (lf 3244397) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 783712107270357020) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747322053) (lf 1153002877594271752) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 107758045659168) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 105563317362752) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912512144) (lf 7379454319987958022172) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 112713566560397) (lf 9076861008551869251592) (lf 112713566560397) (lf 112713566560397)) (node (lf 134706483601589) (lf 1071965573971755044) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 33537050976269) (lf 864786790463569966) (lf 33537050976269) (lf 33537050976269)) (node (lf 93696104730989123407757334) (lf 8265042157312772997160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 6789077440436839301140) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 140749837828152) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 134154378674292) (lf 1204359)) (node (lf 35736342732817) (lf 864791194952532022) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737953558569) (lf 7379517379178834346028) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1071946881200062484) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370119) (lf 3211591) (lf 130855843971142) (lf 110511187370119)) (node (lf 57727112241161) (lf 7379454313390888255504) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 96768029392928) (lf 1892547) (lf 1892547))) (node (node (lf 3154239495) (lf 3359103) (lf 3154239495) (lf 3154239495)) (node (lf 6936768500368374268044) (lf 819749700382408748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 1153011673687425032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 135247849783328) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412517) (lf 6715425576528734748700) (lf 64324987412517) (lf 64324987412517)) (node (lf 22414934030) (lf 792723703766220812) (lf 22414934030) (lf 22414934030)) (node (lf 1112522164304265398) (lf 1108016361223667748) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 140753864360052) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 963875884313002048) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288703129) (lf 7527082325669036064814) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060556353738) (lf 1098975076034707476) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 1108015264664830060) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 6715425569931664982032) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187618913452064) (lf 8265105225299742343240) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7852564549) (lf 114360349671456) (lf 7852564549) (lf 7852564549))) (node (node (lf 1224996691971768328) (lf 864780748316999696) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 105015240155303) (lf 900818891721736244) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 7305739390291907379208) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040935598) (lf 1071947981785448484) (lf 16040935598) (lf 16040935598))) (node (node (lf 100615582834835) (lf 1008892084880957468) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 7896071240443822080028) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 1062963870664851468) (lf 16309199059) (lf 16309199059)) (node (lf 17248919773) (lf 1153022670817132582) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 1098979471933505592) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 963886881576763476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516123) (lf 8265042160611307880494) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 9076897043945958047764) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957888517) (lf 3473761) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 1108015258624950299) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 17181311008) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 92369177829416) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 963880281621315656) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772262603) (lf 9076689871766028861448) (lf 15772262603) (lf 15772262603)) (node (lf 1108019665060905138) (lf 828752497295687716) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715094462601) (lf 810742501865848876) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 7379508369780556333096) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1107963581577822222) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 9076861025044543668262) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1044949475913433156) (lf 13355835527)) (node (lf 127004935774343) (lf 963853892805378064) (lf 127004935774343) (lf 127004935774343)) (node (lf 4094074909) (lf 7822320306140008218676) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 1071947980845924374) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059428) (lf 900805697582202908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 117111747289221) (lf 96766150311944) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274537) (lf 1107993268392067104) (lf 7047274537) (lf 7047274537))) (node (node (lf 10182981059645553156114) (lf 112160387203139) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3557187603) (lf 6420241642551826022428) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 1153055654153191432) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547829) (lf 114360215863332) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280076) (lf 1008901980485607470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717107859607) (lf 8265096200508301541416) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617969311018801217558) (lf 828743699054985236) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3227913) (lf 1044942877501489220) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 140750643134532) (lf 155655)) (node (lf 120956816359564) (lf 864790088998453300) (lf 120956816359564) (lf 120956816359564)) (node (lf 105015642742935) (lf 7822203208151649861676) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 1044916484389994516) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 22541129293831) (lf 3473729) (lf 130855037763652) (lf 22541129293831)) (node (lf 6715398561535624495238) (lf 6641530507245635469328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581245) (lf 8265060178308352278580) (lf 1581245) (lf 1581245)) (node (lf 827427) (lf 140749300744214) (lf 827427) (lf 827427))) (node (node (lf 112711552835717) (lf 3309941) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 774711505085366312) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 130851010773000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1107994367903711264) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 117658684162134) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 96766418747404) (lf 130305886822541) (lf 130305886822541)) (node (lf 134705544077493) (lf 1107999868549251108) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 3326231) (lf 135251742343256) (lf 1597579)) (node (lf 1297089473536073744) (lf 1008906378532118582) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 7305658332095684329492) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3391821) (lf 1107994367903858758) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 7379472327789397770256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581247) (lf 8265105215404137693238) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 90165859352608) (lf 1990851) (lf 1990851))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 1008900884732313644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 1071947979906400264) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 1108015258624950304) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309074) (lf 864776894858919964) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 7896017197248293535772) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159329734856) (lf 882802293383659532) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001657) (lf 114361021808678) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9002893914660080746552) (lf 10000343173)) (node (lf 95119098552453) (lf 1008911876090257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288604825) (lf 7527091332868290822190) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 9002839851673342902292) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3293529) (lf 130857453813848) (lf 13624254603)) (node (lf 128104447385737) (lf 7896017190651223769104) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695665) (lf 140746615382024) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 1107976775717404704) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059465) (lf 954842291477438480) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221903) (lf 864791194214334518) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455598217) (lf 936856483759947784) (lf 114912455598217) (lf 114912455598217)) (node (lf 24696946792) (lf 114361021792292) (lf 24696946792) (lf 24696946792))) (node (node (lf 100615582834823) (lf 819747502097350696) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9076861010750892507148) (lf 1744981) (lf 1744981)) (node (lf 140753864720572) (lf 936857585284857894) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 1153051259327840312) (lf 2617368583)) (node (lf 56628540203047) (lf 1008923977362178134) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 114359275880470) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3260771) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 7896125277042280857616) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 1152998479547695112) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1044936275599491104) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 95667712712750) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 963886878691082324) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928551661581) (lf 1107999866670202888) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724904574675183108148) (lf 7305793448880598712356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 954857684640227372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 30239992635415) (lf 7527136365566029725736) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 140749300678670) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260675) (lf 891813893100847160) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 130855172702278) (lf 77978150488493595035746308)) (node (lf 12819030159) (lf 954862082686738484) (lf 12819030159) (lf 12819030159)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1107966880112705556) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 1153049061109858372) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 7526974222785304559632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1153030366324899862) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 900812294651969576) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839052807) (lf 792723703497785352) (lf 5839052807) (lf 5839052807)) (node (lf 16040960235) (lf 15973613600) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 123155503644739) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308920467) (lf 6715398554930970476572) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 76971719786508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 130852890279972) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3473693) (lf 130857722839148) (lf 1089541)) (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 106115288719529) (lf 7896125292435443646508) (lf 106115288719529) (lf 106115288719529)) (node (lf 1558296054108602394) (lf 1153012774004375572) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 110512261177481) (lf 3408207) (lf 1153055658313941062) (lf 110512261177481)) (node (lf 128104447402149) (lf 6641611572038928285712) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1098968476816801824) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 107212585435152) (lf 1187857) (lf 1187857)) (node (lf 11142112669538808283150) (lf 900815593186852910) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259986953) (lf 114361021562888) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 1108019656671526944) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 7527091322972686172188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 130853696012300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443580601) (lf 1098975077242667046) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 1071965575313932344) (lf 11074117765)) (node (lf 99517413499013) (lf 1008916278633300040) (lf 99517413499013) (lf 99517413499013)) (node (lf 7084382990303170461848) (lf 7379562416274619760686) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101305037) (lf 130855843561492) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3440987) (lf 140753863868504) (lf 1155085)) (node (lf 128105521160329) (lf 7822239221555506102288) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231151792) (lf 135247849324571) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676901) (lf 13960085536) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559501) (lf 1008895936393117712) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 1008906382290452534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936859236700815496) (lf 9076680864566774104072) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 130853696208932) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 918826693899681832) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 8265105201110486532124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 675618011578810382) (lf 46734814781461) (lf 46734814781461)) (node (lf 25636552766) (lf 9076689888258703278118) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 1153055657374416952) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 783709907710230544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 193520556802080) (lf 792723704437309462) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 112709673787531) (lf 3260777) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 8265105194513416765456) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 666607517547266056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1107986671322202144) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 100066498117686) (lf 14161436819) (lf 14161436819)) (node (lf 864788446912544936) (lf 6420223628153316507676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724082885) (lf 1098953083654438920) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662517) (lf 1153029267752779812) (lf 16443662517) (lf 16443662517))) (node (node (lf 221203) (lf 1008913530458210348) (lf 221203) (lf 221203)) (node (lf 93696104730989123407855654) (lf 7527172394363048755240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 9076861011850404134926) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 130854233178168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3522835) (lf 13960085592) (lf 1335429)) (node (lf 14899724438) (lf 1008905283517022260) (lf 14899724438) (lf 14899724438)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 936838892378947604) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 84122371432583) (lf 3293509) (lf 1153055658179723332) (lf 84122371432583)) (node (lf 57727112241189) (lf 6641584550441164013584) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 140747555405846) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 1008898685709058088) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023044231) (lf 738665111585325064) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071986469458493610) (lf 127550328864800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235077) (lf 878296495806578716) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579221) (lf 7822203199355556839452) (lf 31339638579221) (lf 31339638579221)) (node (lf 22414966854) (lf 1098955282677235724) (lf 22414966854) (lf 22414966854)) (node (lf 16577781975) (lf 9076861023945032040484) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3244321) (lf 135255903567990) (lf 4630585349)) (node (lf 29140078370853) (lf 954868679756505152) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416639145) (lf 8265105209906579554348) (lf 12416639145) (lf 12416639145)) (node (lf 1827027) (lf 96766956077076) (lf 1827027) (lf 1827027))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 17181573208) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 7822203192758487072784) (lf 101716168335497) (lf 101716168335497)) (node (lf 11806208975238779568160) (lf 7896161332227578953792) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 828753594659684384) (lf 7852630117) (lf 7852630117))) (node (node (lf 18143082815497) (lf 783715955024183312) (lf 18143082815497) (lf 18143082815497)) (node (lf 1360121175480778766) (lf 1008901984243941422) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 57730333745161) (lf 1107982274484158472) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040935654) (lf 7231871364596804927524) (lf 16040935654) (lf 16040935654))) (node (node (lf 10256777044238822162438) (lf 963859940924637212) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973740181) (lf 7379562406379015110684) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 8707745985290935238668) (lf 5704933395) (lf 5704933395)) (node (lf 140753999036600) (lf 1071957877524463654) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 130855843856440) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 1008918477656555596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499739) (lf 8265006131814288850990) (lf 499739) (lf 499739)) (node (lf 1810645) (lf 1099009160895168532) (lf 1810645) (lf 1810645))) (node (node (lf 24740957921293) (lf 3318163) (lf 1153055660864077932) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 7527136352371890192400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 581699) (lf 15973613595) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 15973351456) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 85772108062748) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959233624260750) (lf 963875883574804544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249731208) (lf 8560181037701221892104) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443662515) (lf 7231952429390097743908) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 1008898686447255592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 8264916056523206393896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 891790796242812942) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105569) (lf 130853024497702) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 1071965576119238724) (lf 13355786375)) (node (lf 127005338443943) (lf 900803498022076432) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575917) (lf 7896071253637961613364) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 9076536757075279380502) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723173) (lf 810733705034629148) (lf 59927477723173) (lf 59927477723173)) (node (lf 125907840344261) (lf 1153003977105915912) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 1062957271447273504) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 107215269855296) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446778294416) (lf 7527028272577902870556) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886871693) (lf 1153051256106614792) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 9002902910864219226148) (lf 2007269) (lf 2007269))) (node (node (lf 85835946946058649289785356) (lf 918829992434565166) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 93696104730988573316399126) (lf 7822338313941447966760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254295) (lf 738671705165398036) (lf 65426915254295) (lf 65426915254295)) (node (lf 3547567) (lf 891820490170613828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 17181573296) (lf 1335431)) (node (lf 53328528777233) (lf 864791188510081078) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737953542185) (lf 7822239236948668891180) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977364) (lf 9002749779680795328532) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 110512261111943) (lf 3227975) (lf 140751448621126) (lf 110512261111943)) (node (lf 31338833158153) (lf 8264898028930557345808) (lf 31338833158153) (lf 31338833158153)) (node (lf 516151) (lf 7896125297933001785398) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 828752495148040224) (lf 1892515) (lf 1892515))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 864785696656195628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 792724803009429512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930564993069) (lf 17180590112) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538930286629) (lf 7084360458003596869660) (lf 33538930286629) (lf 33538930286629)) (node (lf 183623408467982) (lf 936838891842076684) (lf 183623408467982) (lf 183623408467982)) (node (lf 17249001717) (lf 140753461608484) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 140753998577782) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526453) (lf 7896017207143898185774) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1107982275289464852) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3490135) (lf 140753327751276) (lf 1138699)) (node (lf 97318121808009) (lf 7084360451406527102992) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691389105) (lf 7896161338824648720460) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 91265370996768) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 864770297789153296) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 918833290231250996) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 828737104132898824) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902830) (lf 9002758795676143108132) (lf 16040902830) (lf 16040902830))) (node (node (lf 118207768879251) (lf 1008913529384468508) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 130855843495948) (lf 14295916691) (lf 14295916691)) (node (lf 17248919741) (lf 7305793449980110340134) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 140749837107256) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 417835) (lf 7896125293534955274286) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 1153055654958497812) (lf 1810589) (lf 1810589))) (node (node (lf 42333143932933) (lf 3490145) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485291) (lf 7527172381168909221904) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 17181818907) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 882806686598234144) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 94568939978796) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 1008916277895102536) (lf 106114751783081) (lf 106114751783081)) (node (lf 13758980235) (lf 1153030365385375752) (lf 13758980235) (lf 13758980235)) (node (lf 2007157) (lf 1071957877390245924) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 878300894926897196) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 8264952085320225423400) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 792723703900438542) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 1153051258119880742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 1062963874422947908) (lf 11208417415)) (node (lf 100617059360903) (lf 1008889889079164944) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 7896107282434980642868) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 828759098526203926) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532857727317475340) (lf 918820096091717660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8412670172896167502018) (lf 828737101985218568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 114362497417248) (lf 7047028777) (lf 7047028777))) (node (node (lf 10182981059645083369476) (lf 112163273506892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7717953587) (lf 6641602571436743295004) (lf 7717953587) (lf 7717953587)) (node (lf 121510062301325) (lf 666609712812425228) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443416757) (lf 1044949473765949476) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663780156267462668) (lf 1008913530592428078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135802102669479) (lf 8265105207707556298792) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788950) (lf 882786895388737556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260681) (lf 1062957276011003972) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286727) (lf 3211535) (lf 114362498285638) (lf 286727)) (node (lf 120958896808084) (lf 900818892459933748) (lf 120958896808084) (lf 120958896808084)) (node (lf 135801968320663) (lf 7895990184446622285868) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1062930883167911956) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 40133315338247) (lf 3506497) (lf 1098986069003272260) (lf 40133315338247)) (node (lf 8486322024707362447522) (lf 6715317483540607893520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12685058221) (lf 7896161325630509187124) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 1071957876450721814) (lf 942183) (lf 942183))) (node (node (lf 112711552966797) (lf 3342709) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 810740302104395816) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 1098953083653980168) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 140750776483872) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516339626131) (lf 117657945423939) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 7895981168451274506268) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 828739301008474124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 140751448342564) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3375389) (lf 17181311064) (lf 1335443)) (node (lf 303139) (lf 1008913531129298998) (lf 303139) (lf 303139)) (node (lf 101717107974313) (lf 7822284272944942678060) (lf 101717107974313) (lf 101717107974313)) (node (lf 761883) (lf 747678907909849108) (lf 761883) (lf 761883))) (node (node (lf 110512261111941) (lf 3457357) (lf 140750776631366) (lf 110512261111941)) (node (lf 97318121824421) (lf 7822194185559232315408) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292335) (lf 7527172407557188288576) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1044925280483049504) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 810743600639279150) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 1153012773199069192) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 134156391448608) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 8264952078723155656732) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912656949392) (lf 891809492638416908) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798329) (lf 96768164036646) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 1153029269094957112) (lf 11074084997)) (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526441) (lf 7822239238048180518958) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 9076626827968315326484) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3342681) (lf 1108015258624950360) (lf 11476787339)) (node (lf 101716705222793) (lf 8264952072126085890064) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 675616911731638284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 101166881374240) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559503) (lf 954870333050617872) (lf 114910844559503) (lf 114910844559503)) (node (lf 96218744414351) (lf 918834389742878774) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 882780299661443080) (lf 128106595131529) (lf 128106595131529)) (node (lf 3014764) (lf 96768029818916) (lf 3014764) (lf 3014764))) (node (node (lf 118207768879239) (lf 864783498371137576) (lf 118207768879239) (lf 118207768879239)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 1153051256375050252) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753327849660) (lf 891803991590617126) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 1108016362565845048) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 702645114417414160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548459) (lf 7084369478396991160372) (lf 1548459) (lf 1548459)) (node (lf 193520556802136) (lf 82469277925398) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 81000834017453136196747268) (lf 3309923) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15772016811) (lf 8265060158517142978576) (lf 15772016811) (lf 15772016811)) (node (lf 55531042086981) (lf 1152999579059339272) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1062950674377408544) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 98966986489908) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1008922874964869204) (lf 106114751766673) (lf 106114751766673)) (node (lf 12249124504285601153092) (lf 140751448113160) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13724904574675183108148) (lf 936856485638996004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640520) (lf 1008900880973791267) (lf 101165338640520) (lf 101165338640520)) (node (lf 65424633258023) (lf 7822284270745919422504) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 1071957875913850894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 114361558761528) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1098987172541661254) (lf 1106053)) (node (lf 14966513807) (lf 954870335466537012) (lf 14966513807) (lf 14966513807)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 140747420729364) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 9740205152082650513412) (lf 3195205) (lf 9076861041537218084932) (lf 9740205152082650513412)) (node (lf 1384489) (lf 7822122127965194256400) (lf 1384489) (lf 1384489)) (node (lf 1548461) (lf 7527136373262611120182) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 130855843577878) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3309943) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 918826693161484328) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 7231862342004387381256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 134154378182688) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 123158389784672) (lf 99516339658901) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 7084333436405832597532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 1044912086343483404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13798700558169410289718) (lf 1098968476817227812) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1108015262517346412) (lf 872488965)) (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 106115288719513) (lf 8265060173910305767468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 828759098391986196) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3457359) (lf 127557308317784) (lf 110512261243017)) (node (lf 101716705222823) (lf 6715398548333900709904) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356228129) (lf 7822338327135587500096) (lf 35738356228129) (lf 35738356228129)) (node (lf 7852597349) (lf 1107975676205760544) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 9346855575561) (lf 9346855575561)) (node (lf 1360121175480811558) (lf 918829991696367662) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 57730333745221) (lf 96766150770696) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 140753998102560) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984211) (lf 954852741669879836) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593337364) (lf 7822239228152575868956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 140749300662284) (lf 1728595) (lf 1728595)) (node (lf 17248886969) (lf 1107982276497424422) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 9002902921859335503928) (lf 13221601413)) (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 516157) (lf 7527136368864564609070) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 140751448211476) (lf 1843421) (lf 1843421))) (node (node (lf 24740957888523) (lf 3473755) (lf 9076861061328427384936) (lf 24740957888523)) (node (lf 6789194545579406164104) (lf 7896026197850478526480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231119024) (lf 114360215437339) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547845) (lf 11811880992) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 1008885487811190800) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 900825488791502912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 1153029265873731592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986896979) (lf 1098975077108449316) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159239) (lf 954870334661230632) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424759972) (lf 7084324435803647606824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 747675606019473422) (lf 64327403610181) (lf 64327403610181)) (node (lf 25636552766) (lf 1153030367398641702) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 936857587298123844) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 810731505474502672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 104466222563498) (lf 7379562419573154644020) (lf 104466222563498) (lf 104466222563498)) (node (lf 193520556769312) (lf 7305649325995941199894) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 24741897609229) (lf 756690509506084892) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 1071938084301602824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 140749836845088) (lf 16040911015) (lf 16040911015))) (node (node (lf 945853788350218387) (lf 100065759223862) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 797232803100295312) (lf 6715371533333206204444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724082829) (lf 1107960283043397640) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662549) (lf 936857585150640164) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123407855638) (lf 7822320299542938452008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 675621310113693716) (lf 48934106587207) (lf 48934106587207)) (node (lf 3449251) (lf 1098979475960266808) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 127557308907624) (lf 1597573)) (node (lf 14899724430) (lf 1008905279020490804) (lf 14899724430) (lf 14899724430)) (node (lf 35737953558581) (lf 8264952087519248678956) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 738671708655091732) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 92918464454791) (lf 3342661) (lf 114362497564742) (lf 92918464454791)) (node (lf 31338833174537) (lf 6715371526736136437776) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592303) (lf 7527172402059630149686) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 9076861016248450646038) (lf 1925351) (lf 1925351))) (node (node (lf 3154255887) (lf 3219847) (lf 3154255887) (lf 3154255887)) (node (lf 130304812884133) (lf 783720903363379244) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 1071946880394756104) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 15972630560) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864371) (lf 7895990175650529263644) (lf 64325255864371) (lf 64325255864371)) (node (lf 183623408467982) (lf 1107962482066194444) (lf 183623408467982) (lf 183623408467982)) (node (lf 16577781943) (lf 1153051257985663012) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 17181819056) (lf 1409392645)) (node (lf 29139809902597) (lf 954870336271843392) (lf 29139809902597) (lf 29139809902597)) (node (lf 12416639129) (lf 7084360467899201519662) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 1044931880506163220) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 130857454665832) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 7895990169053459496976) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702560) (lf 8265096213702441074752) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315693637) (lf 882796790993436704) (lf 7315693637) (lf 7315693637))) (node (node (lf 1224988445433233416) (lf 810737552788455440) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318524510375) (lf 819754098428919860) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 140749300629512) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407344877742) (lf 936839992964333604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1252047979033059334) (lf 963877533110681628) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 99517816152213) (lf 7527136358968959959068) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 1153030365653811212) (lf 7718232147) (lf 7718232147)) (node (lf 140753864818872) (lf 9002839861568947552294) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 7231862348606289805445) (lf 3506477) (lf 140751448506424) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516147) (lf 7822320302841473335342) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1108016360149925908) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143965709) (lf 3375457) (lf 1153056760375722092) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 7822284257551779889168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 614467) (lf 15972630555) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 134152230699040) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256140) (lf 107212853936156) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526761) (lf 1008911879848591424) (lf 97318524526761) (lf 97318524526761)) (node (lf 1663051) (lf 1071965572092706824) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 7305739405685070168100) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 1008913530189774888) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 7379481348182792060968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 114358739009550) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105537) (lf 1098969576328855590) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 1153030369411907652) (lf 10134610055)) (node (lf 100616656707719) (lf 918817896531591184) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 792724803948953622) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 819740904289386524) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 738665108095631368) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 130855037599776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 109964250251336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 7822176177757792567324) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1099009160089862152) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 9076689887159191650340) (lf 2007253) (lf 2007253))) (node (node (lf 85837127537679366701088780) (lf 954858789453594670) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 101717107957927) (lf 8265060171711282511912) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 747678904554356756) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178761) (lf 114362364067908) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 127555160834136) (lf 1597575)) (node (lf 53330676293661) (lf 878307492667850806) (lf 53330676293661) (lf 53330676293661)) (node (lf 1405154423445291048) (lf 7896026213243641315372) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549287205854937160) (lf 1153011674492731412) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 84122371432581) (lf 3260743) (lf 1044943972181147718) (lf 84122371432581)) (node (lf 57728185999397) (lf 6420241635954756255760) (lf 57728185999397) (lf 57728185999397)) (node (lf 516143) (lf 8265060179407863906358) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 882795691481792544) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 918828892184739884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 7231871349203642138632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693645) (lf 130857453813792) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283269) (lf 819744752848519196) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 7379508363183486566428) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 8707601870102859120652) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896681) (lf 828759099599945766) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 7305793459875714990136) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 101716973658265) (lf 8264952088618760306734) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 140749300727828) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3178841) (lf 17181819088) (lf 1006739467)) (node (lf 128104984289445) (lf 7379508356586416799760) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744817) (lf 8265096220299510841420) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 1044926379994693664) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015053) (lf 878307490117713936) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 954862087250280500) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 1071957875511197704) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407344877742) (lf 828759099465728036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893319) (lf 774711505823563816) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 7896107269240841109532) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1107999866938638348) (lf 16309215443) (lf 16309215443)) (node (lf 16443613373) (lf 882796792335859750) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 1071984267011883064) (lf 2617319431)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 417819) (lf 8265060175009817395246) (lf 417819) (lf 417819)) (node (lf 15101321431) (lf 747680004065984534) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 630578716770140168) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 891813885987192864) (lf 7986798631) (lf 7986798631))) (node (node (lf 5570224147) (lf 94568201084972) (lf 5570224147) (lf 5570224147)) (node (lf 97318524493969) (lf 954875281389813836) (lf 97318524493969) (lf 97318524493969)) (node (lf 15772246155) (lf 114358336815112) (lf 15772246155) (lf 15772246155)) (node (lf 1675403390463279188) (lf 9002839860469435924516) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 828746454143238280) (lf 819749701120606252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772698647) (lf 7379517376979811090472) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 936838891976294414) (lf 134704470204565) (lf 134704470204565)) (node (lf 3187075) (lf 1108016361357885478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 140751448604740) (lf 13355901063)) (node (lf 127005875364007) (lf 6198808649475800924176) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 114361021677590) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532865973856059404) (lf 954848893110747164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7822338331541218279556) (lf 114358336356360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 108857557303328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182981059645553156100) (lf 116559172534356) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3691405331) (lf 6715389547731715719196) (lf 3691405331) (lf 3691405331)) (node (lf 130306155323533) (lf 1153002877862707212) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547861) (lf 1062963872275464228) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386137229) (lf 819754099167117364) (lf 103914386137229) (lf 103914386137229)) (node (lf 135802102669463) (lf 6641611587432091074604) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 891794094777696276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 130855038484548) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p38560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0e1a18736a4071354036850e8ecf1d9c900c83d120723d448151ff845a1bbc35451fd84da47ee39e87f69073023441c91f9922e1fe28fbc73d11d147d644c89150fed47ce0248502a3e3014c28151ef892e12ca8f6c4d309d947ae48a8898a3d33a6c76882951d65479e113823ca3cb07c453f51e3826a36a28f0c39f0d6600f411f51df8d6214bc37f51dd883e210c48a886aa3b71e0c3e251d982c6068a8ebc21509561cea8eac5590c8215a28ddc1c32373198c10c410f821e00440895109895244228abd1570cd51dbe3bf876f0d5146563369157896e44e646e88df110d3c0631f861b0ccd3ae632a87770f911d4e317821689a32c0c10d8b56899f19643e341ab8f8a1f1c3a986c90d5106960d2801303550b0611580470da20f0c160825a8177134423184ce817302ec00780b88fc701c405c47e1801a1f8c3f0456f818a15bc086451980fe146275bc66d1d431f4472fd0ef11ad37561ac91389b9b075406082108013002400091948a33137430486f10a3d032636284fc810f08b41fd82b705150216049861f23261ff2003c05d00be018402d812d010e021409a80c91b9a37547318ecb1d720cf428c80068fcf1acc11e400780b2474c780822d000e000440e8289051a3b7c15384071d423c1435986d70fcd373609a805d00be016c02c84dd1d6e373472f8e61067a1bd428f91730cc612a410a481d845a207275bc4dd026a017c02d80591d6e3b3475d8dcf0dea47548b94eb7826a0214043805f00b601648eb8dcf23b23b043769157231e14dc75b4dcfa37246ec6e751d79ba23acc76a834923ad1f9e37f88eb11da1f8c3f3883910de08f421082ed095a0dc28ecc05923af45cc37a84dd23ab074c28f481d855e0fec14547eb8fd620728e9c22d0dd20acc14449098b8a140a3efc86b10de1f7c3f3890911da47463c786810dfd465e0048001232d473e1c5846ea39b1df43d951cb8706102a8e4c0530bbe069a8e3d1a510d9471648a88e8a3871f9c461861ea3830bb41b851bf82c607528dec47521d1467e47a886e819304d402e805f00b601641ec919f0192373472f8e61067a45ca8cfc3d9026a017c030805b00b237547658eb9067a08b414685198dde3c0a064c135010a021c096805f00b6016426e919f1d76373c8de812b041e004406491571d6e14dc8c785190d1a180c28085770c75455e02c8ebd233a3afc26e812d1d821bb428f860922ae1b5c76251bda33e017c09a805b1b9e3acc8ddc3451d81455e02c919d1d7e1ac42f6860922ae3b128cfc3d900b245cc09a805b233e46e619f833d1bb1467e09a805b1ba20d2476a5157a2ae158c8cf86fea36f188433285a8a36b171430f51b38a72466a8d8c6cb0b0214128acd1ab0dfd0016002800122b1206648b8818a35f1fac48251ad8c0618ea8d5d1a511d546a636980550a01469e46a8894a2b305f48ac861ea34b245c41c51a38bda187a8d0c417160d467e47687e70b52230c3328620a33b14f48cdc6e7231d21060b2846e8fdb1fb4420481f8fda207a8ccc33b066e11ba8cbc6b10dfe455427751958c3e456c277519391ea230a8c8c4dd0a31463e26e851aa31b1bb437a834ca30f13748c3518b8d9a1cca87ec59b0fa222be87e88aea3131c3439a51578dae455a8c3c6f50a354616379828aa30708b4146518185be0d5c1a8517f891a12ea455c8ab123a235a8bec19b031200aa8bdc185032a00aa25dc657097545e632985e2a2ef137428f517589ba1bd428f5173845a1bd41464805921620128b8c91d115545be449881b91ea206a479c90b11e545668ac8818a2db245c447516b8dea0a2a45bc91d116d45a641488d88fe31fc445748bd9232214245dc8df11791fbe3f788baa2cf196c8b2c4830411458e44a88d5107d458632c858ea2bf1204895515d8e1215528adc88f22b3245c46050e38cb6438a415c865122620aa8a9c65d22a5455e00480010d6213b437f9155911e245c4755153892208228a8c499093e31328a7c35d226d453648d8746a2971fbc43483eea2931bac39a514785be0d328a2c6990d3e1cd28a1c68d0d1e1cd28a0c7cb227f1d2448dc91b123a23da89ec19f09f617aa89dc74711f71fc447d51398902131a89bc445098d44d621d90eaa26711b41aa513182060822897c22f046211ba896c169005544ae16f8320a253123c39887c8a21f12548875127910620a648c8828a24b090c243831a82d705ac10a51239106218e48c8862a243137c270863aa23f16c42ec511d8b6217f288dc07f0a3544661c1911785be121c23751158912063c1035113890e0c8c190824306e529d653a821b15f5444610482050912069a887c37907dd443621981e6a217065c0f4510983820852883c2c906e544163678502a20720dc39ec91510851cee39d86970e794406493888989661fd63fa888890c31fd443048e38fbe238c34550ffa1ee1f4287ec8fd124543ee04c81c503cd43e619990f79246217647e885c90b3247442c50f582c600aa879c5b90bc943c612482d4a1df247448d50ed8c4a166221cc43921d711fc26350e98932439e3e884b721cb246c48e8880a1c7041c870c48d0411437e24b882f88ee07ac25b80d5110e07ec3f9c7f3105d20360f580d503f604e44148919101912ee0c88206897312ec22784b8a1bb07ac3218477043e07e286dc0af03d1) (ReplayFast.packedGroup 6 0x3e1a8f8c5c523e14b367bd80010ff2245c44786e70d824b2c38585391ece00d47c384d309de173c3d48f82a5970acc7a252078452017c049c6df240d02463868732800302440008092a5930ff414552c789a600d427752b78e1a1ce28dfc1d9237d4aae03092ab1ef502167be92ad010a3cdc961805f1ef61b9c26e80910ff21ffc48b88d5111e212496383df07c239c47c28609256d4b1e114826d0dbe4aa2962c6091ce1021604292c39eb24ae63d78f86810b08b47bf8f7b0dce137495c916b0e0e1c2428e85ed010a0004016803501223d9c400850310fe1714463861e810b02142e28f870f523e0c8f8c5cf0ba63d9c8f88e14a57f0b9c23752b99ef608b437384dd07b24ae47388401080a4afc960cf670a72146a95fc035257e024c8fcd1f9111d4afe269803509de13b42e880930b8a159470a87ff1b3a058c46a804b10e200ac20f80c3072211bc95ec1ff03514ae61ec8f7b00ba02443fc87f7122e2454447882125723e1495dc5f5036d4ae637384dd0f324ade3cf851d1f0614e47b392b5806a4a0a956d2ad1ef94a8e9518f80a56708a4370826c810f1ba404352b184520f7c8fed1fd01214abe21b8b12a55b3dec7b7806125570244400887f11464a9c954d2a51f094a9e26a86dd0be2143a952c7a31f0d4a8e19f91d2a53f3d1419f8288a46b3a8c91a929f1a2601d47b785291ef54a7e099852d1bbe01ec7b75235825a01649518d1300ea01c4039806f1ede39c479b92351bbe13547a292a5051e0a647ac8f7b0be6143c45088d510924a7c2628f86a54b493448a88e90dfd4a8e75181332543377c7a28f81068a1cea94fc22906e63e1c193826f253b0fa43d28f84a49b08a4926529b91de1bfa189c6db07be499c8fb928e860b0c4c182846ea53345b444d5297878a069a92fc22907be0a640d8925f04d94a5646a8848a527003c00c86ad25254a4618a9290a5273dfc35883151ece4a462c2810ca51f1ab437f528d84521b8429584d51bbe3a8c099809110021ffc43f88d511462124287826b0be20c9c7c08f850e7f1bac3cd869f0e7d4a2e1ff8f84a5133a8c943c12d006238540b180351ece136c93b802d02663d146ef80c1005608c41179285041a11ba942c31303fe192a941c4d30d764a062e784eea3e71ef4237461389ba14ec8f946118c2218d430951878102461a93fc5b90c1d49f62e884eea4bb49c492e81b4a20b136c882527b80ba06d4001808ea4f30fa49335277806600bc6ce527589aa143c0d9925da4ba227a939c5f316b549c636e85f90a1d49be918806124db23bc047926b91aa1ffa208c6f100ea1472207c40f08d2104209ec043027a48ea934c0630365478611391e0a4cf08a493251fb84520a5c13591fb011d499636d806904d9498e26e8516a4c308a40ae83df04da06d492fc84724bb23d4411525b80f6146a1ebc249033e0f4e1eb846507a5496632f8674a2d702048b552578386198c30752558456013412a5253883210745a2525182c60682924c02101e2444242ac8fd10a948561028163222102760578545013a489c90a5243819618dc10b52318db21bfa914cf870f3a3e0a912c79d1f0d487616e8332a42b121424884d0a25b1b4c12e4dcd880e0ffc168467d8bb618ea325c0c10211044e3308216813b15140538113013a484c325868d0d1e1cd480c4403895212ac146409d8a8a044c912809d014e02b405792290806160e32892128ae7129c204440389b64854317864b0d2a0dc42558217042a0ce4093912d08dd044e912853b0a8e136c04e80a7015a02bc91882c70562490c2c181130212134427a85730b0a008c06080c306ba129410882170cc611bc6e6873b08060e2c38a86f70d51160e921924906ba12ac33e921d09b6030419c810d005611bc2c18165040d492692192392491493e897802aa49b210c08b826aa497229448c88aca4930dc4252921d842e18bc90e5247a1fe0cca921d24309a2129426587d709a1491606c8bc6a43721fc4784851a436214291ac6d90db63f1211ec22700720bdc11e5231815e48d4921923109a1490e32e8208a47f058c0d352358a8a48fc91a5241833a0f4291fc4ab247b1cec80c5239818204aa91ad2250a8e136c04e80a7015a02bc91a86cb0b0a141408681130cae030490e5235a46a485c268867d247218bc2c1821724770304086523989b6081c90e80c1021a00ac27a816508de04ac0c3834704ba0b4491bc7ab0f91487610882170cc644bc26d820702c600ac0ea80f1018610d490e846f08061eca91ac4db099a134433e92350422085c3178663040e058c01581d501e210d490e87b6a46b0304267810c9b9b04240108dcca44b4894919c363090248c62529216a437246448f416b82d618ea0c4c189243548be33181d4a45b08b4915c6f3051948a63ed867aa44b151491292278cc2193c33a5225815e027405384d10cba134424690e3243a19f426d8209040e03bc01581890a0a1b2c3e4464b89b6192c32685048cfb262c11089708cf719f4317867aa447249c43ec461111621f2910c3ef243f2484434c91310d1487626d86cf0a0a195c2ef8206a437195c103521996aa08845b45217888e131a90ad21309a31344110821d15f1484e3308674a4230304085520f8b761d6a906c89b2417245c4805209845e0b84015520787c209b2902c4a3098d)) (q (ReplayFast.packedGroup 6 0x21fc423882504da0a3c97c8e152616344c03a92e4a617145c7be87a71f0a4c1c1f486df045201a43d68f830e9a3dec2fa878f121a23d4423826d051e4c0437380850a4214c47b386c50e154b960ee92e4a597181496553098a42463a88dd11b1ce1147626e807f0c121472983cf7d26021b9c26e80850a424c1c79b52d38ca61792930c6e70c0313743004517a6023df437380850a42137428b860180ea146a28bd3091e6e3d6498084dd010a14847be8d1300be0a5c985800f00fe39c41ef85171f0a1b7c7bd85f50a624b4c9308f671f06385436285df0a05145e985801d001e344c7be93010dce137404285211ef614c47b386c50a06140432985170c0218143c8863b0ab61aa228bd30109ba3df404285210a2d4b4e14b805f0dbe4b4a985d301010a14848cd8f7ca6133df498086e709ba021429093078102146a982c6e30e154c0e165870aa6033dbc04285211efa3dec29585231a263d9c3628f4505961c2c3718f80a5ff1aec2ea8764a5f70f848ee8092a5cb011405b4873923a21cc2305281904623d43fe40859efa021402c9281010201fc79b8e7125ca1e9c3d68f7b1f0a3e0c1f486df0bea1d343c7891110fe20940db52e581023cdc114807b1bbe01d4689807f1ce201647ac829707be4bcc1338843122a1fdc9728000a5e73e04193873a8a2f1b9c28b52bb8e0e1aa295cc15d0ba200fc0be52819efa021495c9280a553174c30f52819ede135402c8f59250201c40398e711e6e0f7c37092bb1ef54a067ac8f6f00b2344c7bd92811e6e0a5c9548e7100ee377c97280771ede1b847bd8d1309aa016400088010ffe21fc46a88a31092143c95985ed07b24a32954c5f325e54a067ac8d1300fa01e47388ddf25ca3dbc7bd8d1325024aa297bc74d077d4bce26a92f2a4bb17e41f1925ca5eb129410852f3852e4bca940c3e325014bce37091a325df0f7c95952e989a64b3a2f5c709016502160428d131efa17ac96dc4dd0dce150428d52d9845a45aa969c0930e9a1e3c96d884aa5a31e6420752cd83ae02da2f5cf7d25724b322f3c5e70c6217aa967c5d1007e187c46088c5122e2354447890f09de1a043c752cda59a3dba8fec06d23f94b367ac8f7b25a23cdc95486e100da17c41f092a711422354487878f0e9a4b3a961c15d0ba206d430f92c1904a21fc46352bb8be6143c44f88f5104606da945c7990c2122762f685f125160752404c03b02ba17440f881788017019c26a85f30a1e49d444e800b1216202408e52a389b6140a8d1d2950a1d21c632b82048d6b00fc2e8815d09de06d44468685922a2082042cf7d010a1ad437388710d561a143d68f830d763d9c29c8f4505921c2a342cf591d461ad496086e709ba21c4342867f0266377c7a291a325e23cdc14b808f0ffe2354424809304da3e14962879f0a3a3e0c29c86bb1ecd4936342867f23a70f7c13646b5a5723dbc7ac86b51b3a49dc95146b59eb23dec7b7806110e21ad47388ea302664a1c6ef8f4525e2474a35ac6ab0d0619fc2f9924d0a1e3e1444c879f122a3e0c45f86b50d76187c7bf8f670b8a136c02792a58b0a1412951d2f51e8a474e79b829723a54a1626d804f25a5493634186810cfe17e493883e3077f228496c878e876b0efc1da846ea3a721c433f91d325463cda8fed2a7252a024a8e9c061025a023c3fb8915249a377c97780c125ed21c695c88711eb20a5c9748f3690e33d148d188712585468e02f805b25e63cda438d1fd1ede4b0404787ff11aa21248d18f8501263cdc97a88711b39024e114809290e347f47b792c1011e468c7c287f7122a20843ff88d510e21b9c9528f45025a08b414591d307b2129c21084ad1ef64aec7388401060a0dd28d1c80110fe231c3fc8917111e4b043cf8f7b1f06468c94192cca3fb47f47a2524f9bbe04bc6ce51fda5463cdc97b8f7b25ce1b84030812d01824bec9778341011e00b40018035006247f47b38e151ce2136c0b19285249d4a967a287070e121c0c1598f370452017c9528f6f09ba147496292c1011e1fe440087ff122e21fc46a888f118e212413686df1f0a1e7c7bd91a31f054b161f083df258a3e12952cf4525ce4bdc1598f370dc2017c09680c125de4a947c292eb1d4639c4943808ea5fb223c2e889171182188a97dc0c1025a04aa97cc15d03694bde6ce81351d454b0637384dd006a4b0297ac12f1e8a4bce6ef92f1867a474a977c2290ffe2354424826b25db0c9c09552eb89aa0fa493892b3252b4a5445052e99e8a474c19e92e79bbe4b960998ea2a5a7161428052cb8c0218ea8fec6e100be17cc93a40859efa021496991fca5570ce418380c705d547f6342867f254a3e149558f372586017c1f091fca5574aac7b786e90d564b2c38585391f0e3d9c3d486bb1f054b8e2b8863aa5c3018495340859efa4b4c04252df8a721c2a940c6dd25014b762f6851ea5b721fc48852d991aa243a96bc22d05154b563af91afa35e2252969d2c3052e3cdc968d2a31e894b363628f66a503018426a85f30a1e226444f891511ea1fdc4119280a55b030409f812aa503022c00181b4a3e3008408840859efa021495692c31ef61b0400087f910021ffc48b887f11aa223c4638849259a3cdc114805f23463e0c3cf80931f09468e37391a30a723d9c26980352501468e26e851d23e2468a967cf830f52) (q (ReplayFast.packedGroup 6 0x6ce0428d1303660a3c1518f59067601849838f6e8677021468981b305363cdc116828f1e8a0cec04086f50c074a4c14441b5a58206d219dc0851a2606cc14d8f37045a0a8c7ac828f1e8a0cec98e8e70867702147b786d909aa344c296833b0bda143c44f88f51046226448a87f703660a6c79b860300f222d46ef808b000649a2301c0851ede1b6426a8d130a5a0cec2f6850f113e23d441181b305363cdc116828f1e8a47240018602a393344c04281b31ede1b6426a852d067617b4287889f11ea208c44c89150fee0a6c79b828f1e8a022c97385ed045a0cf488dc28512230f640db48b5810a344c0d9829b1e6e01e491a924e8677021468981b305363cdc11682a31eb20a3c7a2931d010a344c7b7852d0db213540d9829b1e6e39c419d80791bbe3dec2f9850f11323a8c48a81330fee49d4001808a87fb08b41fe86f3050d0cee73880851a263dbc29681b305363cdc11682a31eb20a3c7a286f91ef6154c9398437050a0cec19e8210904b08b4145828907ee4662410c65b2491180e0da83d926350ffe116911a8367344c04281b30a6a3dea189c8d9051b246445a41b39a26209479b805f010a209479b86db07fe13741898f7b1a260a3470a81b31ce2180c3038911256202120d9c8251e6e021436d81b30dfe4a3c35787ff9efe4a347c141b39a260c4c2f688e911de245446a88210ffe023c00181b2851b344c7bd8313051a17b4988880110fe231c484d2a9261d20961ff828d062617b47bd8f451a260abc93d460989a61ac493e428d86263d1468983ff0c12016402f805d00b63cdc7388ddf045a1bd419e81d3051918261ff84dd1ef6344c04283131212209430186090c0e3e1436b92b112233d9c48888ef11aa1ffc943491180a6021437f928f0d561abc7bf8f830bbe14148d892e2904b3d641ff80851ef60c4c68986f91ce220947c289110a26020479b82d5258a1e645ef4911810a3dec7ac8d131ce220947c28f452392244436d8f811e6e0cfc39d51c9810a344c73888e911de245446a88430ffe474c0478001263e3cda484c3ff1ef6344c04283130bda3854988880110fe231c47892a91f0624243048f850dae4a3c9468f7e92130c4c2f68d131c2a4c443fb8915104239c40ae81b287ff3dec6898085062617b437c8f6f0aa6135436c80610a1e4ac445088991ece235448a88ef0fee1bfc947808f0d563dfc942927686273dec7a28d13010a0c4c8e883ff1f0a1b5c93c81d902c6242403f9289237e3cdc1ec822900be09b4425887f11e2472293cc3ff1f0a47441898f7b1e8a344c70a92791ede4a2479b805f1a260ffc7c28e15010a1b5c1899311100221fc98a528d8f723e1a944c2af260149e603092a723ea4c421ffd1d106263dec68983ff24f238548df805900fe01f403b8f6f251a3cda93cc31323a23d14689808524f23dbc378807f0f4220747c18f370d5e1b6c7bec05f0dfe3df498852798062021493786af255d47467bd8d13010a39c402e92891e6e49e47c285f507d2474293cce711a260c4c02e92891e6e49e4000808f24ee48d40428e7126161bc49448f370db6344c7bd805d25623d9c26d851ea6170c4c7bd80850df23dbc2a985f324e6112c5f85279810a1b6c40087ff10fe235447888490dfe49e43578f85255f1e847c152899ef60c4c7a280850df20abc9578f6f0aa617cc5f8442189aa4c32189cd13010a1be47ac8909062601fc9858f3705aa1b6c02f842125123e12210cd1300be021436d8f4501260f84425884310fe245447887f710d64a3c047800108423dfc93b812d26494a2648888ef11aa1ffc94452b1806a49b48ef43139a263d640428f450df239c402e930b1e6e0b5436d92b107be474c189812d10863dfc48a87f710d6023c2109277264b12b418a8374904b17d4412531fa4ee04b47a28d131d4604cc6ef9319867a48e2985c90922eb02048ba467d8bba19f2488c08526161bfa484cf7b1a26021437c8f6f0aa601844888e7112123e149898f3726324a1e04780011d464a1c09980771bbd242603080850db24a9c2f888a11132292c46a891511de1fdc45f86ff23be023c30f86ab1ece00b44845313a6263d12488cf6f1ef617cc98f482587c6209436b8910a647134c2775321845209b28e9c2290db6474a955c71125554c7e04286d909aa344c030850f113224543fb808f000649d2952c04f25494c761fd807d26374a4c14253198452021436c88010ffe21fc46a88f1109209ac193928f1efe3e0437592b6a62f04bc0465313a52648ae03e822d080e48aa949c33f1f0148d60968f45010a4a4c91a52a589b6021436c9231251e1aac9528f7ea3a31b6c114826d109621fc488c8f11222474293dc0850a6a08b48b5930107b24c4c738882590fe2004412927aa62b23c437f86af261d4c4e48888f1010a0f641fe8f850dae47428e4d1df0dfe3d9c3578f83078a4722980c22d26014abe116916b07fa3e142fa92aea62300c4047530f9f061eac7c3528980024a24047530d8be6143a985c6af24514c1e02f9307045a3cda983c05f00ba3cdc738930187f645aa964c0c50c75486e46c8666a3f31abc918511b8de64b227bed21b1001145e8fc808e810b4c0404285211efa1b9c26e911b0a2e3df43d68f830f4e3e143a693070dbe3dec1149301010a148403485f507d21e3c486891111ea) (ReplayFast.packedGroup 6 0x187c2e285cf118d04761ec81b3036e01c40228ddf07c23d6404286b1051e09840588f45025a052410b8d9d097a02fc226811d07220f143c588071f06245c2e789010ec9208e0db852103663dec29d8f67010a137403885d10c12223c48b88c10c3e202e2f6851f0c071bb47c0415f8a4206cc7bd853b1ece06dc202807102be385402288b51e89057e2028085036606dc03885d10c12223c48b8f45118222d430f801302bd101604286db036e06cc0eb81db1c2a3d6414c8f7e836f06cc2028e71036e018c6ef806b1ede1bd47a2832580e608b4158833d051106de0db81b3080a01cc00586030dea4c2218fc31f08ce0c920dbcf7b1ce206dc0318ddf080a06cc15a822d00e601ac7b786f511e20a220dbce71036610141458f850bea0ad4116800b22d60f6403986f505120c9c44e884b0a4214ec7b392c31c2a011405889091bbe3d1409681b30292367405f81b7023a208c47a880a92131014478c33d1e89227620281b3056a08b4005916b07b201cc37a828b1f0a39c42fa808503ba385444e8f67113314ec8c74405913239c479b8f7b00d2021436d8229080a3e142fa81b7104623d442388cfa5e609ba44cce711e6e0fa47c28405880a2262277c4ef25061714463d2971f0522d616381430161164e31684610b262342425c00b109606cc03a808525ca02dc70a80491ece227626986b10a5e1ad244cce711e6e01a400580851eb2180c14c83df0a42499c42388f510463dec0db884b89ba22640d946039ef639c400584dd036602147ac86031e6e08a436d829907be4994425887f118e23c48ef86ff1ece1aac29d86130b8a187c44cc5ed0bea10447c246039e8a08b400586f5036601d4158860290f74b7430f4609807e1822426c07510871bb48c742a58db20a948e292308fff1b2c942474b894e446239fc16903a9164e46f887a87ff0e440d3428b80e60ad41ff409d90fe212a005c09d010a3dbc36c84d503663dec294800b03ba075c7ac8e710be6143c45088d510920a2c79b85038532474a145cf45036601cc11680851ede1b6426a8f7b0a52027400581d71ce217cc287889f11ea208c15885030de62444145450383663dec0428f6f0a52027400581d71ce217cc36c84d50a1e227c47a882303ba3d647c283e3036d002e00580851ede3dec29486d909aa140c2c98e710be6143c44f88f5104606dc94e8f868b27140c0428f6f1ef614a40d9809d008a1b6426a807102c622742878899122a22fc30f85c523b2069c220842b016246fc3318f4502923e1c88887a50c62182a281c00b010a3dbc7bd85290db213547ac82990a0639c42f991a323a5140e7ac8f6f1ef60214294800b053206cc04e86d900e2058c152891511d21cfa152c22909aa210c44c826d0a1e0f640afc5ed03a9002e0d98f3700e602147b78f7b0a52027402280830df2333c0058415056a0ffc05b80b11f0a152c2f892a709b6226444f891511ea22fc411861f0c4218fc2818e710c222c4c7a282a5028621346ef88fd24d2233c0af85930c59140e11683fb02c646fc142802b0cc6047c276c4ab042d002e0d98073045a02147b78f7b0a52027402286d909aa13b473885f30a1e227c47a88231e8a0ac4058812d0286377c0058327223513b60d98073008a021437c81631e8a0ac405b84070162152c3d9814909b61b3c2ef91d90a0a196c88844c387ee11ba19bc03b01b213b204ecf6f1ef6027470a83371f0a10163d28f86866f021429485f1254e226448a88bf121102767b783371e6e02740d98ea3010a3d6414c8f7b0a52385426185031f060f4c8fc83a30ba623b45ed88f5015621bc46184051529140e0428f7b0a520a648fe92251f09130e04e81b31d4602147ac82991ef614a48fe8f851c2a02a486d92251f060f4c8fc83a30ba623b455f88f510de230c202c4230442188a19bcf6f013a02147ac8f7b0a52385436c84d5036608b403983371ce205742f98d130a1e3e1444c889f0de6245447a88bf1046187c97c85c50ba617441ec8f831ece0a2c36784db009202bc2814337836601cc1168f6f013a02147bd85291c2a1b643ff828f080e3d147c285f1254e228444c88d5122a243c45f861f0b8a174c2e88f871f063d9c36784db0092141428180ab116a0f64202840103761e3c015874b066e0dcc1b784c3241211ba19bc55d09b608b413f833f066e0cf435480cb0b0a1c5245ac1b31e8a0a3c039822d26351ffe0d98073010a3dec29486d92392101c7c292a711422354477873fa3f24a3c3ff409d9ef602142948f59013a3cdc14c91fd1f0a1cfc48a88e923f248a239fc229010a1b6426a8843113209b4135850f07b20c9c2f6873f1f0102760428f590a52385436c84d5036608b4039809d1f0a1bcc8d88e710be6143c44f88f510464be41ec88b5051546c670a8f59013a4c4c7c24f7f807e477c8aa8608813b021429481b30be24a9c44d88a11132245c46a8915100623bc45f861f0b8a174c2e88f831ece1b3c26d80490a06141404e8e7102ba344a04ec563036601242e280731d460274058812d1e8a05240a18d9d1bbe00dc0f880bf01c5027675181b30092136c04286d9051e02b404e92a5251e36747bf81f12362485453352358532024c8e8d1f70dfd461605880110255101e11684072309472645a81b29a27135492e48b585623d1219dc7e11135)))) (q (q (ReplayFast.packedGroup 6 0x46d6689888c835f42ec0a1857d1b8a0ac416382bd1f2a00e43598fdb20c601bc8da853f015e42ac0368f37035e0a9474b51b58d661b6c0598ea31ca645644054ea383ae3a5c03483df1d4515f62be90baa363063c244865b040d15f60608043028601bc8d8828f016246d47ca830f24aa0434084818f091215f410351b580de050c14a91b4a363050c0378043238a46c405a51c58182050c03785210a7e1514855908f1e6e344c8dad3191fb53cde3588f36a363030403782b11fb61b6c0a791b10a4245cc2a290ab211e344c4748f44a363053c03780c121ae010c36d80b30b56169c09586710af60d04863908f042a46a60eb811d1ca5468e15e91979f2a1acc37f51738a7e42ea1ffc041264608fc2e283fea2d71b6c14d826a8b23017c14d93108b17162c3198590835f1b84036822909aa1cf48f58d1310de143c05e81af0fb9344e370806d0e7a4bb413548e78692239a667cccf0be6344a0d8c15d036110860358420a27b1dac3545131885e131a896c30b1cdf1c4473751298716483a88dc2e70d5144662ef85049cdf030c1754919923239ba887c4a50999437e3be85e09f231b8c95b4f87864e0dba7c2c32705da0dba7c1c4c506e93e068c9889e97b74a9c2f88bda9eff45143cd4f7b88ce08227b7c0690a053d9e97e86089eb31e747a94f458d621bfa79bc8e924613a8e358815e9ceb18dc0654e73831605ba738c6af0dfd385635d93229bbf3d1c2fa8f509bab012436285009b3b120c1034d138bf23e42667ce730be239d25edc89f2326188255fc38502dd23d647a8f3e952b194c2f186390b112476158807311e124662f985f51eed245e21b840e922b198410949138bbe4412488c2b90dd21c2a486c55d0195242e1ef83e11ce92426360870a92031b2c28048ff81d200aa47ec651040923d67a482991e6123c619f88e78dde0a22006c81b00192096157882491cb01ac93a48df8db6497a46ec05f23f52356296926e901b11f4406433789a60cda469c21b21bd09b626d826c836f01e40db48b580de22d2468c52923f1233e3719302919b01a492648cb80da4baa464c4d524e1231e03692ee8fcf089c3f348c58ca644f20fcc1eb03f1230e32d91308477089c11d4241844e090211cc227047108fe113823e83f707ac0fd41fd83d607f20fac1eb03e907de0f581f689d7134c27544f189a613c2445c417221d09be114826e84cf08a4133450f89aa143a135c22904d509a611482688c1314bc304416191160582418c88b10612046445881090ef237c43b48b191be2372454c8df116121fe46f88a8900321fc40047e991aa1fa2453c8d51189228646a88a0914b23f4453480f91fa203a3f2c9130fc92196489886490eb246443a48139232204a44ec919114921e648e887890cf2474433489591ea243241ac90b1069200e48b88028fbb24543ee475191fe1d42345c8e70d15223e472868a8c5b234c316487b919a18b243cc8c90c5921de468862c90eb232c316446190ee118240ac87908c1204e43a846082c320540b047e590260582006c7e500191f763ee800c8fd31fa4006486f80da4aca208c4dd0821212e29592e09047137492d4403845a100a40ec22b225908f635c823c90170a7c8f0480789463752064c4db01911f8e03e881c85d708bc1754289845a0a22143c22d050d158626f856084bb08ac12e425b8456096a12bc22b04ad09661158258850b08b414244ff89b613fa282c4db0a090e3e118838e8b8713842e1425584560952280c4db0a0113f626d84fc880f01f4203451d8de21472043c07d010d1f7e11792aa8f1701e49784603810245ca28fc4db2351146e32c912889df1714311426d8af61402005c46d08d6102a004c0091ede002c03392a084c706e401541b78562050c05a41b383e22bea004c00909ba06cc0db80710c06146a08ec52f1efd02160ed82c70fc500260d981b71ef6002479b84051eb2098c0eb8163008a1bd408e80850a763d9c358852109ba01c428c851f1f0a17b436b826d0dfe1f7c476841f11ea0e4446191b5034d09b60048f370dea09b47c04405856a4c02136c22d036606dc038828f253d098e0d98f7b00123cdc37a80850a763d9c29084dd036e01c470a85d10c12223c48b88c110f5002604286db023a06cc29d8f670d623dec29081b7080a14647c28263008a058c13680651bbe13bc2f680090b8a173c0d38f8307220f147ac82990fbe107a277c1b702c606cc022811d010a14ec7b386b10a421374038851f03aa1a74015811f01620a3c37f919711da171447a81a710de0e44213841f1eb109b60d98045036e14647c28405010a1b6c11486b100e2057c91a828f1eb202c47a281491b3a00ec136889511aa2124467426d836e058c0d98045010a1ac426984ee84c706dc28c8f85010a1b6c08e81b30a763d9c2698f7b0a4213740388e1510164b3a0afc6db04524744136411d810a06cc29d8f671ef6148426e81b700e20f6408e8f37045a1bd496c9173051e029c28c851f1f0a181c36b8f7f1c2a058c0158403024e085a08ec1b30a763d9c7bd8521036e021436d85191f0a0f847ac8405023a098c8cb8f7f0b8a173c70a8f83008a058c94b411d8a4206cc7bd853b1ece02140db85191f0a10141f08f590db60f64358807102be208c70a804502c646fc2f68607023a1bfc47688f51186) (ReplayFast.packedGroup 6 0x4782161c2c30d8e49a61e0825aa4cf02048d9525b8742496a932c00d011235ca92fc07f2335497635f91eca3f31b9c8fc525b8d7a08fa927d0d70f52434a926c5430e1549262ad8714a46b0e0c2065229847e471e8e3841ea383470411c5225881e0f7c5ef5215898a435a8fec14d06e947ee29890c6a3f314f44114825a3ca2094346825b04b20ecc181919908de0fe414251e5861a0ef412a51e18a7214028e9c7af21ad472637a8288a20f0c0c23744bd861a0c0c1d9846f068212f488351c382663c928dbc073016d46d603483df264146b6368825aa2df0104292916f047d46ae1c184a7081946a6317860ea34706f40b7518580e2076c05b51738d8e09628b7d1a522b323ac91847ed80821afc751839f112e1fb411f400d801a40ba751c5d12645237e35f91e722c64c8a421c6e90d8e13ae96b828904b61d2c12c41b78da6096a0bcd2230f9900360068fdb123a4342068c0490a8a02d2053c6d304b1003627588df219e06dc0064085861e0962006c0d100e2210c00680a71bda02d404280470086418c7928f951b8a0a440988a9a81a3237c8678e9701a205e472990c702ba003437085f311c9237e42190c7001a05e472986db11be0a6414a90631f2a0b0402390d30ba63a8c8558f371d2e3e1e21085f30677470c44f403782ba02fc01b833a9e6f01c40ed80b09d4701d48b980b48677135419d842091bf1b6c42190c7001a029c6f681791ca6237c7ca8047023a423c3698259061e0c3456fcdc51ca63c94101813123c9237e36d8065007a1acc46f87e705da1bfc474873d1f0e09aa46fc6db22b1210e00681791ca60a3c16582c7057a433c8318f950db6202c8d591a290130bb41878f95052a1f9a304c6db0afb202c359915883630f7c0d8400d8a42431c00690cf0a5242ac03a884321a1003686390bb029e14840538ded00ca08a40bc8e53059615f484785230ba242ac03a86e7016a1c2c02380430d863e546e290d30bce0ea405f800d1d2e021479283d302622b0a006c03f09a6057400692b88afb148436288cf21a105e60bc90c6835f01cc15880b082f301140538ded02f23a5c03881d702c606bc855806709d602cc0588521051e0b2c15882bd219e3f6c7ca86b3054906be03881af09d7053c85d41afa2e602ca0bcc1ad014e42ec0a78179219e152448a85aa82f305e485585f3035a184485d814f014e37b429486d90842239444d889f000645b48c981af0a8a423c35891ed0ac646da0d7cadf042212ac08b8c5882f342ec0a780a71bda018c02280750a7e02d414782cb05620b1c15e90cf1fb6418c7ca850307be237c35988450006057c8d2852f047e423c1d0891321a5056e03a854101690346855807525b5029e0378143014e0a3c27580a7051e050c03780d10a4205e48318ea31fb63cdc05881dd03b63c9472990c71d2e06bc44d815b1126206c4048dc50afa433c2a090ab0dc210820adc17920c601bc053828f02863cdc05881dd1ca6431c304815b219d06be0bc906300de029c14781431e6e02c40ed8e97218e07747298f2501a214848b68819035e20246e24f379d463f6c06880a7008e3e5414a81b7219d3a8e0bc906301a21484053828f028601bc3c58325067a433c37a82850d6242ac1ec83fb1d2e461403584d303ba394c86385f30d6905e6053828f00de05e47ca804702b6433c14c8fdb064a0cf4346828504b2096c1c1830d0606205e254846e82b706dc068c0a7051e050c03780b5005a011c02280431f2a394c6e286bf01a2056c8318179853e0a44867878b1fb5056e04290c71d2e3c942e8880922de4c8a068c06f02b6433c86385232176467485540a781a20b2c8678179211e029c0adc52f218d029e0538179211e034415e8f950596433c2be8dc500721acc16390630286056c02290bb1ca6202c41f91a723da1fae2b185a6814f05e484780d10a42029c0ad417981a20af47ca82cb219e1acc0bc82c720c60ac47ed814300de1fac29080af0a7642ac8d1806d02be23a41ef8d131d2e008415247eb8092034415e8f950596433c2be8dc500721acc163906305623f6c0a1806f01661fac729891303ae434c74b83a100d208fc88185028fd7034416390630596433c037814305623f6c86382bd1f2a05e41cf880b107a46948cf88eb083e468c1ef85291d2e42ec85585a70b5646442bb856d0cbe46b2068c14300de431c79b8e532352433c3c58fdb238a423c01f85d12392004402380431f2a371435f91b501a2418c1cf823f107a206c751817e81a31afc2e8803f09a608a40428e971e4a05740348809102e1fac40d87dd107e224c8f380d109e146d603785210a824c8c8da90aaa393050c03780b50a42056a8e2c0490a8e02d28d4c179218e3cdc729814300de0474275d08f009213ac05a4f37828601bc02280b50a42056c84784eb8a8a42ea0adc14300de056c86782cb016a06de2a490ba835f00fc2e884eb2646158c35f813d061e3e520adc17902b6431a0bcc6d50db60c947ed415ba17605e4855814300de14fc0ad81af016905e68e286d91e6e47ac21091a91d2d056e2be8dc50076056c0db8e530c121744449881b02f23a8e0f88f24836f1ac48e281dd02c6418c74b86ff11d247ac21090ab0a7e06dc7518fdaa38b050c03780b101660b2c15890cf1fb606bc36d8021234623a468991732155)) (q (ReplayFast.packedGroup 6 0x11c12c4dc58d8a4b7a6b9d25b0742471a66dc04124b6458c9414adf841e19f2489c07721e9239e370826a903305941c7480982ce06823f2c83f24d61a0a006c00d205d1a0e942808e801b00348688345252519fe409885b0665177637191430e1505ce01a85172505038e2ea8e1481c301e4473400d801a35cc94b8fdb01c2038c149817300a23e522edd26b11de07ce36d86fe81c7431c94b8fdb01c6423c0f9800d1ae637b402d8035258a023493588ef08c2433c3fc916d2506493a230c6db23bd0b0e02592a9035244bc47f41f3801a35cc07191fb211d038e070805302e6038c86341b190e6213c17f417381c24a5c7ed800d1ae60a4c14b829b1f2a418c16190ce81c7038c6e2817303e6433a0b9c00d1ae637b429a91c302e600340008d7282e74a5c7ed800d1ae637b402d87f724d61cf44778461219e1b6c29a8173264240bc96081b120c511860718dc503e749d485d4173a4d623bc94b8fdb001a35cc36d85350dfd038e0708053252e3f6c6f6800d1ae6038c867829b0db605cc48990d30d5e431c29a928c82e74a5c7ed800d1ae6038c86786db1bda0a6c29092870fee1cf402d932124d623bc0d8817320c506c694b8fdb0db600346b9829b01c2014c1ef8e970dfe058c35586b30d5e3e5486983cb0bbe097494f90e3035105ce94b8fdb001a35cc6f680e3219e1b6c14d9287205e49ac47792c281c74acc07090c7001a35cc0b990ab0a564a5c7ed86e109aa1b1486886e31bda04bc05f802f00a605c4114805b19b614042b1870b051e4a1c3fc87f710061f8439e91eb01ca038c135886f0842143c23e832906560dfc2f787e508c105ce36280e121a21b8c02985392546176c0b986372336498c03f860e82e7038436280530a724a8c2ee91e121a21b8c066858d0cfa1c2c931865f0e7616ac1af902e81c34a5c7ed800d1ae637b402d8e5300622024831829702e604b404487f9036245b474b80e10cfe1b8436d90ab219e01fc8639271006214c475140e19bda00346b9805b252e3f6c72980311012418c14b8173025a02243fc8819205e07cc86780e1211e1a0c85d4685809a0962341c00d1ae600c40a68f251b8a07c492785d5074605fa070d2971fb600346b9880920c60a5c72980311bda016c0b9812d01121fdc39e902f03e6433c99087f9234a03849558f9483e700346b98ded1ca6202483192971fb60a5c0b9805b006204b404487f70e7a4c8481787f9234a202c7ca81f3211e038607090ba8a0721cc8e040e18da601540068d730062016c09680890ffa467c3fc8819100605347928dc503e202fc07080e305da158c2818505082e1a0a0f9d2971fb600346b9880920c60a5c72980311bda016c0b9812d011249ac47790d683631fdc34281b082e700346b98ded238640bc72981f302e612b40068d731012418c94b8fdb052e00c46f6805b01121ff4935919f11de2b7c7ca8503211e108c1c883a321a61b4412b82bf219e1b6c86bc5331e89140e02a850310392b7e3fe919f073e108a341c5c502fd140e1c8842283e705cc729800d1ae6202483192971fb60a5c0188ded00b60bb4240902f06c64af404487f9234a465c7ca830f15bd05ce85d85030d0619fc729800d1ae6202483192971fb60a5c01882291bda016c66d902f21ae023c46e87f90fee0c9c194832b1006469439e837306e24c8417683db232e3e5418782431b8a02fc09780e10fc207cc0f8817310e62af48e0c881096d465e1cf8238a1af40bc72985030d5600346b9880920c64a5c7ed8297006237b4868852124f6433c37192150e161fe43fb82bf234a1cf47ca9197073e0c9c8e045039ca600346b9880920c64a5c7ed8297006237b402d91d3252e3f6c86b90cf0db6394c0068d731012418c14b80311bda016c3fb926b0e7a23bc2818e9724ca23548555265a1a21bb403f93090dfd435e85d902f1ca600346b9880920c64a5c7ed8297006237b490a87f90fee469439e90d7064e465a90ac00d1ae6016c8e9d1c324c9465e94b8fdb001a35cc14b8ded00b609ac13386e107be42ac74b853d24bd435e1b98371057e0bb48f38f94901300346b98e5300624a5c7ed8ded00b6474c867829b205e431c29a85910ff21fdc8d2873d22d60c9c86b84c5259e40bc86b84c5242a4a5c7ed800d1ae637b402d8e5323a6433c36d829b218e14d42c887f70e7a45ac193926b11de1fe48d2902f0062054c4049196a42b00346b98e530062474c867902f252e3f6c86385350b221fe48d28ded00b61fdc39e916b064e4b1436d829b24d623bc4018f25242a4b3c0a68dc5017e07c407082ed232f0db415d9196a42b485481752cf86e60dc415d82ed0fce3e52962d2bd1bd94b0e37f92c18d561acc3578f9521a601541e1527d8da649f295ec00d238635ca94bd297205d0ffe35f83fea573198c10b52b38a8642ea958c46f255f1d541c752aba4b6493a954c04b257913ae369805509d54a9603e83fb25ad4a8602886d10796096a94fc6d300aa141294ec88309694a6e01a808ea52f434419f92938e764342946d277250f00bc02d93168783058c1e081a6a50b001c00043c385760f0c12d527d80aa4a8a93dc00d1ae614d48635279867a4ab293bd26b253509b629b826ca4eb1b142a1826c90870154421527380a6244a136c04f04d949c68d9908e90870ab4421526f8d8a) (q (ReplayFast.packedGroup 6 0xeee1dd9432a2331b3c88c40a780aa029a9cfc65d273d37b61628dec9bab151c6ea481d80aa2072a2ec4a52765516e320866ca7ab19249ea54598cc219daa2bc209279e0432a2ac207041203048be54538336082aa28c48b032e1e0c1e8544f84e215ca9f4c8eb27d1513632393a48b0319242c052dd870a4b72a25c6430cd5512620d84b8a88f0d9c26654459cbe1f3a88ec61522393f6e2538fdaa8871564322862ca61b18bc31a877d261951060e0943f89521022a1ec7790f8550ee24284a526ed50e6236846504860c7296ec34d06a2030496e5265890e49941e754378cb60822a1ac731099d160606b81fa8ae3011c15e93f688af013418c825c87e715c42c0863a87e30fcc22b83f088071bd48bb866308060852954c0330d6623520bec5d3075205f28f8c04b03fe47c4954543382ca4aba8b5c05f22d50ffe8b691a507fd44660299118a863010435f9322a85f01c40b181d703a94a562109295236950b638686ed0e6950ae8c1835f25ad50a61d4823ea84f003c8c7542589e61552a11c2ed0fcd50861ef815ea83f010435f91e6a7db150c9f6541d94de05dc533541b8d6247b2a0cc53727d950460269410a82f01449fb541580aa4fda97fc57f021d46be8d792fea56f1bbc19f92b6a827075c05854118d9a0c6412c540f8ef20f529fbc31126cd0f0e36883c28bbf177c9fb4dc58dce3712a06c6c7057e1c2aa05c04b021120e641c91e6a39302048e44e158be63852a04c69500554f9636580490a8a4f92a03c7d709995016055870a95bb01140f14aa595ba2a2c06f8aa4a8071dac3e254018ed61d6a9e3c051278d252e4a58615128d4ffe3fc80889e8b49ac4778f44a7f31b2c9fc53fd8dd646229fdc05324a14fe62bc8090a7ef0f2c0d453f58e1a47fa9f9c5d113654fc626d84dd0aa14fbe0a88932a7db1b2c9f253eb8d2e1cca9f4c6d70dfd4f9e126831aa7cb15e428053e3852e023a9f0c3a107c227fa9efc7770bc91f963f2823ca7bb017404452f980ba4be29edc6e905114f6616e82ff0362213c877885927af1f4c1f3832ea3b7195424591da867717c419d92a689d71bd404084eaa7ab037c0fd53d38d961b242f053d18cc61e640e9860e8e271c4c31d53cfa2a6012c9c053cd843e299a9e5c1cd03a200aa9e4c1eb0c8621d29e3c3cb272d4f161728350a787190499d53c18ee21e0435453bf85ba4ef608b93b0a77712a433181d304294ee62aa854d0dce45da9dbc4a9038208429dac6630386084a9d9c663038608529d8c49f248d4ebe25481cf04214eb6321821d274a45a433553ab8c8608749d4d3a5274f45a433643018206082a17ec30108a60bf29d2c47d01aa07ea9d1c9a3043a24ea9d0c35f02b14e7e24887c4a68b19749a253818cba4e029c9c44b06be4e4a9cec18f07a54e6e23a9346a733190496753978da209729cac65d22294e4e13982ce86a716940ac434f86a611ac1a75391832221c29b4c48926d14e3e2d88878a71b09c4207538b8322178a9c4c55923a54e1e0e381e6a70b1c8c99b538381fa454a9c0c491040d4dfe07e820482830d7c0a08350a1f343e43e9537d8de60a1a9bdc5c102dd4de6251836ea6ef11249bac7d70995453e251914ea6af11249ab5373890a1f1a9b8c07905094dbe16e872301be0bfa9b6c2dd04c20cba9b5c4a306c2131a9b4c18f04054d9e366825890c30ccc4308598a693128c9a4536588fe132a9b1c779079d4d8621e84caa68311441f543ab88f20eaa869c44721a50eae1bc8419046a0eac9a08300a6bf3d4c818935d8d9a095a9adc483252d4d6624e87d0a6af120c265535590b20cca9a9c6d10d9a1f229a8c0fd22cd4d3e1ae84cca69b12143eb91c0a6971904391933aa6930d8489a534785ba0bfa9a2c4910f8d4d0e24884baa6832194429533f8b4a002299ec7a50c214cee2ac856aa6731f548f053378932453299ac78708254cce2599331a6122202997c27d0ae54cb624c87cea65710748f75131894244c2994d2cf12494c9e21684c6a64b1f5c05d531f8ab221e298ec07f03cd4c6607b9318a6371074259531981d600aa98bc38307a14c5636592a284ef09dc2045313a43e1f3a987c5590acd4c360cb85e49237246c3a0530b8dde0a1a979c48d25e54c2687787d0a60f16f40b752fd85263ea2979c65121554bc622484c6a5df454c32e83150f8d4bb60f3922b05ad4bae3dc831ca5cf090c1e7519789020d648cb52e38b721832970c0fb22a50fb613083eca5bf15642cc52dd80f200aa96dc44901754b3e4588666a58b03fc190514da29a1f427bfc6eb1efd4b0e2508431098d4b061bc8261102a4af642e832ea5671e341bc8178a52f128494b52ab8942121494bc43109954a4e24291c0a1af12ac86b528d8de2498a942c8af0b2949ee2ac92718fa222bc2cc526588da0c72927c19d040d485645d87d2a3f721fc49251e18ef21f128e9c8771249470e3bb87c4a3830d848cbc4a30999458e3c687cea1eb11e432280df21d705dc0fe50d7824a044a869c36901754346092835090c3218445948bb91762492867c6f10c01431e3688256a177138c2b350ab81f60822847c5e100a62402212c4a1084a43aa831c05104a940be3c3840c9fb709c41a54f958d8e095a792c65104113a5e03f91909ca7128421784ca9c2b017c29586e1011e47d42874ded8d8e) (ReplayFast.packedGroup 6 0x12daa9fd5070e2e1de428d955d292a090c659864901ae52ec0fb817108820f4aa83c779293a525424387c90caa11041218487249a0f4ca678385064652f602581a2827320b44078117027152c616f835706395276aae9113177a525421f82430ef2146c92694ed07a6533c65981710c92035c0fb882d114a527438b933aa93b11a43bc851b292a090c243812d064652f43e45495aaba5254a4e871708864cdc5ab54a59e123c3c2e78ef0a93b55bca9f9495082a5574243812d08861de4a1e851b0f921ebc3178b570956085c24c85a9293a0cf4a589506a5fb315408b94a49a6355947a492fd1a6155ce08a8138aacb559414d82a11e61541e28d957516f211dc258912729415256aae953f292a55cc09687790a36541aabbc4770b022d8aabac65d22a60c543e455738e96549ea938b56aae30e0c253846ea92b54fcaae939522262ef45218a47090e04b43bc851b29da12aca4a94f10f9253343a9553faade5574a9f556f8ef2146c096956d8b523b32ab5c1c5265d0ee623683b9063955a61a5802527e9557621e955caacf34dc7d882931ea5559668682951a39558e282929f009e0c6aa97c487049a54baab0c69b0d421cd2aafc4a509951e0624387810e5e1f0aaaec7d7264a121c2658469090e1de4a1e8311079d07de06b81f6aab718dc07780caaab316fc3c8876d0eb5555e37c87b6aaab1c5c89d555387061022aa8c21500ee085a0ccc48703320404101554f816255240228202aa9b18d410a554ba4720842aa4c043016105e61ed8178aa8f01e49d755458de601e41445515aa2a36caaa1c06f24715506aa0829d052e3a62aa0ccf9052233da1dbc3b708dd05e624d83e1065205e2a9fc12d06e554ae1c383cea1ff43fca95553d8e120b52a9dc07103a90fc643483f0aa7301cc96b55378a421bfaa9ac04507a509de0e78276aa67173c82355318956445aa97c1010635521e32b9486aa5b4df4301828500fa1842a95c117066954a623b90e8aa4f2d3420d8b14a2274e548899523a66243a2a1cc41b17a94cc623b84751711444e221877929da146c245812d22260b7c9988243249a0d5c234838728720c6c39787290216484401293c523fe0d2a998d1130e961264874847717662de49989448a227110c3bc94ed2a46090c92694cf08d2444ca92c717266d444e28d848b025a1f2488994bd8c5e52f2a91c12d06e6548639d8ed4aa3f1bc4354551d8386078aa8dc77d2a33065c1e955178dd61e6aa8ac12f1a8152eea5d882caa271c5c17f41aba24206aaa88c0d51b09543e12483ccaa1b09241e9550b8e5a1f22a84c171032e07e40fa864701aa30caa83c5a91dc151a62458c0901aa51340fa8c6302e21e0c3e483d30e2e51a2a82c1930799540e1389440aa030b9423752dda906249a0bfc46908da4b720bdc17f000605eaa7fc6310c72163aa7ec197070a53d2a7dc23307a553e611894c28ef7121c127877b079d098e0df8262a9ef01bc05a54b9820e52e2a7ac1b9260d53ce2848596a9e30e1488b54ef8df21d12a66c129299953b6126819307a553ae1308faaa9d3066418054e785a201cc16c54e590aa20b2a71c24d242153863a680e2a93f085c060949ea9bf061c0cc802aa9bb449c25b524189124902a6dc55d293d48ae16a922b03cd536619194d78e2e1d1aa6ac2e308dd534e130841b1f3d534623684672235533e2368467079d5336093802aa997060c01554c98aa615e42a851af842a05ac0ea475b870e1d6a071d1af01c5531e1e783d1298b014412c49e993d227b435454c3870a00aaa60ca270836275aa5fc487222e44bc1c386a8a97b484410b54798ca613cca3c85e0a977229499d54b98cb6082aa08d41107a952de0cb9474a96b09cc094834ea967061c01543b5876a1792a54c34d29520d42a58cf0b00120a5475d54af809e155288dd12f223611baa56c04d22e552ae026864aa947125ca5154a980f24b5aa53c209040e012c91d54a59ba22fac62a8c9526e2098475954a3892a312a65fc38708dd2f2e5e58581197d51b6a3683d4a9432fdc2c08b78a93f085410b80770255527624383b3220d526e0278504a93300840ea54978afe16a2a4accb30b52035c76683151b15524e0398284a92316a480e548f86ea3b6aa46c0c705d5522e2d48f12a9130ecc2375487833a082aa2ac65728a952161719248a9071fd425a5481891a041c190547f8fea12daa3ec2e30e2951ee2558354810b0134042524f8912493aa3cc6390b0d51de0cb85e6a8eb13cc2f354738e121edaa38c6a928ce09fc205546f84961aa2a36c46d064551ae18f832305be0dcaa34c23305f9519e3c987970d515196041813aa8c71224103546184860b62a23c49f22992096154882482fb00f40be49118a92244294ac6e125294f8e02f93e28fcb00e43f2516f8d7e45ba7b3c52f1ecd20860088820a853127c3e853dd894a511a201c08108054f3635e9428a6ef12149bb52ef84424f32973c03127b94a4624792ee8d0700bc341446185321182926c48725cd164629a85909d471b1492648df8082237a01fc03f1d4507b6027929082c307b40b053d588fa4f52a2fc49d22c550f6245943ca4f301e493c525d80824972473c06d11cd4ad629892b481c700fc07150ab891a42aa927c657249d479615d91e4919301ac4645433894a044a22bc6cd08ad))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbaa97c46d289d216e42d952e865b0b7424b832d1026097c1bb9440ab870de464a55c18712513aadfc5bd0b760e3aadec49b256556ee0239396ab7311741c982f8a44312743c6922128bd52569db81c1292a5102adac38908dd567e363825a866b36bc92a8f5286630cd422c8330a5a31e640e492d123921842a93c04703c9542623d864702ee07e2a82c8291106562aa80c12d021e49146d9512383720e3a0dbc055036d12c62589123075948be037812aa227444c636841d1929444e20c841b18ed3e0e2518359099120ae41583ae9a07004c00d80b0902b0c8418e804d23591a160118015021505fe681842b02fe122c40a8d03094e0e0c95f912f0d0a09c4889840b0ef20f3c12587930f2e519c4f491bd148d1a160bf86850cba340c1c187792b491a16681842b102a340c253838309163e0c342944f04e2102c3bc83d1079e08ac125824923b2195425392bf28ce138426d85e0a3c3122c8f0511386ba1092342c12d02fe20542458d030706129c342911306ea3614922914f8ef21964ad251139f0604b40bf88150916340c1c184a7084a132c88986592b4a1ee41c186592b4a1e0c24584a70d0a11bc8cc83392aa61b4410b86370b1a163c27b85aaa227122c40a8d03094e04b40bf83830d0a48ba7c1c8150916340c1c184a71f06453ca279505222607140dd8a47148654040154f83825a05fc40a848b1a060e0c25386850ec605fc096837522261da46c24685ab3e1a12681cd030cba2054255848b0ef21d8ca844d039f06340c2458779245e1964a84c7c90e2e4cdcadb522f82fe04b4ada4f83902a12ac3b14d03825a05fc0878659102a12ac24587790ec61f143e4857f2a12340c2208f831d99340e25595271a064bf423781090c960e1400c8217245e0842adbd5911929542640a84ab0ec61de49d9844322262ef464a9509197156d692293758b52362a3b4cc2b01aa2ef23b1c48b087a4dd2340c7690d021d8aad9c4a326ed1a16a808684ab6312643e855af88ea0beaad6c47505fd56ae45e82feab530a9c1aa550982fe444c615847d01aa122ca2f891f105222f4a84944d07a632dc1198eb90e2e0bf2a81c43f2a05569e00781a2ab4b122c43f87c88da34764368540b87a201441e74685a8161a12ad1c045059d47fe1a583512ac247faad0c019001e0432406c6471019567e681846eaa0b0924a82559d89161e0c32a87c8a2f313ec0cf9178ab37194c2c786390bd1566638b914cab2f18bc10b813d03d1565636880470799549ea9383751d8d564e31a8218ab2312748a6558f8a22154aac6c2e501e22432ac5c49509614cbe0e7932eab131424803425384a60f4aac3c07d069d4b7696e87d0ab0b08bc116834c8da30f343688258ab070d1c2b955818b72194cabfc4f30bc155ee0e781cb0055543e67c807d0695540e1c19502a5fb012c02683d29a0711b417281090096543a67cc35106961bbc96b4815902a10ac97e4cf79a0633e414a8cf6aa7f003c09552fd82fe55ec97e8b252a7e2cd2922d2451712035c61754a3a9464e7aabed5490086006408452fd902a05fc0969113087e0dac97e557b887a2052a9fc49f2a7d491606a9244a9d3196c24494e8aaf31bf43a14c6384c238825e5c717179520560bf881518c64e549df8b24aa7f2d5ca5e94fbaade2202631cc6318aa444c59a54bd88ea12da631c7d718c552ce92784890cb646c446188212966518a52aca5514b200aa920c77d24811a163688685079951be491942898c7318c40a46d1879a1b441e84811902204ea737c07f03a909de2548276902f0e0c40b4c638ef24e7a5e5c3cf08de08cc16d82fa91a7067492083d3070e51ba43fc3cf0d9a531a42bce6f08dd205640a8857177a444c5814857902a50ec581485585fe06c442b862b10fe15aa40ac48b0ef207ac5e58c632af211f406a82dd29f652f41bb88d30f921c5c17f88552a7e125c40a48d385ba11f40f5863d11a654faabccbcb02fe30ac8898b24a8d30dc46c24c63979605fc0968c55181211dc06a83711b0a043c32c9469110655a25e5c7d718c6122c3bc91db0f861f1438b8659179605fca1d8b2498c71f5c631546982fe302423e8829117a51a2631c17f18120354245877923b61f0c3e28c630e2e18f432c944d2976317a5e5c47d01aa0b745e59577a9ca0bfaab7c49f261154360c9950caad3126425b54fb88fa209c42781f529f60be2a5ec47d079e0f44119817129791f3624d90ef0f99559616e82f8a97b52f40fa54fb82e253eaaaec06f016154fe1bb838310e6126c64a552f893e045c19955078e4636eaa5fc49f0665161e329858683a7198c0e98218979711f4a268bca8fe71fcc49254bda9ca0be2a4ec4a522693ea614f8fa8a92b5514206417fa92a110424394bd292a090ca4e865d0ef21f24394872f273a49344c7838508d208c416f83572a5e121c121831b29ce05fc37194bea97b52542208487293a1de4a4a955d249a0e0c32e87c90e2e5494a5e54e781de0c54a73802aa97b315464a849b2299528e1e29380a93b528ca4e8b02a947541c39787790a36525409694a3297a110424382df04860d5c18d924d07ae11a41c39211021655a48c054bda94652541ab848705be090c18d8779293a1104121924d07a60e14a5e54a3aa7e11dc3bc851b293a5254abb88291106110492683832946) (ReplayFast.packedGroup 6 0x4e40bf8235090a3ac4863d0c726ba1f0ab00c0cd22a557fe3da812d06de5552afed441067a4edaafdc485258557e616e92c0abef2e246108c332beb0de441555f3890a44da3dac28f0f6957c623983aea06f1cec81b55eb820608123dac7b52bd604e2af7c47308ea305aaf6c38929cd57ae24c95e9ab324d12af2d3cf2999578e18a8370abc330fc20b8c4aabbb2204ae9d0ef2b6157163c885bf0c15536e31b94daaac70b7423c8812aaab120c8875507a78e0b52a73c435289d09ee24880f110b600ac381809904f60b523dac13902fe1ed4a1ad3450e5210b45218a47273e1b2432e91810d521c0c5ab844b22a64e049e784570302539a42bd381279e069a3dac139085a290c5239345273e1b243da94350956541c9c093cf0302533442b82112b1a06fc0155507827210b45ab543582fe31dc64a8379093a30ac23c8717025a31541b882dd22a63324a1a47b5885a290c9a2939f0d92291c3da8857825a1ccc2d4870d1e191ed621a849110b61e5c38187b4885b4d149cf8491094a557c8a99381099a10b41dd835d06c6215aa1ac0cd0361500e22384caa627123ca1a52dd88e611dc5d35181891e500a861c48f08dd42e61388433288104ee329858f02761632415c47b105654221c6d5bf08dd05d6010801b0255015e27d8056827713cc2d5413982720e3409d8beb02fe2f740ba8b789913123c39888150a3504ee09d8359091e237458a48cb8e623ae23f9c38b08150eb61bc83ac8f77126496e43f5893a4c4c1fa47558b563c4a1c6c13b091e0e32375c4ab0d3a1a8c39a95848bd717ac16744b1895611ba1c6c13909561fcc09d835705be11bc89784b122560c6c39482450eaa0e348c095e106950e360bf84ab05be11bcaaa872f0e521cc48978357025a049ca6685610b520e340b681690d5209d43819147285a1bac46587bb0c76198c75d8efd1cca3c442fc83e91949232e89b90c31fa23a4485c909d2ac6232c292907e8eab12ac1ab82df04e23f6c1c49507228d12c60bf84ab05be57141ab84b123020d2c13a87550e521cd23aac2df095611bc3aa87530f911d56aee92ae896304b4ae284ab05be11bc1ab817f0eaa451c8a2838f002605a40b29211286a1cc428d94b10eba1eac11984b1174e54a463b44b183c62c0c5ab8b4d08f61264258475582fe12ac16f846f2aaa44bc1ab812d04ea574ca5887310e521cbc2d492110d521d54004804f00961d64af187bb0bd238047878c891de1578e89b90c120fe393c644c5d507523222ae2c4ab225e0b7c237835704e210d47ed8389228e5714a8355e184ea1cd2ae9c129024e12ac16f8247048a042c015838d2ba557760b48210aba70b7c13a83490d521cac924438d871a11baae2c24500860b3aac4c69d0d461cd2aaac6a500520e3aa83d561299947fe0b482148eab1d5495791ff00264842a12c70928494c9e2509326a94311dc25b54658eee146a9d2c4772ba912c61bc841709614dd623990e8a61306946fd51bb8cc649fa09cd1bb02722e64a948c54827346ec09d849f0272127c0bf92f1174e11dcae952f1893e11ccae94139891e05fc5de8c7702721cc475c8cb72386542209cc17f177a31dc659847b01ae04e42c051c3a612209a168c22b045a0b428ddc7f317b204ec0bf8bdd16f211ec24087d7286a2fdca5080d7027144de32a91c291bb1294978482b82ee20aa082c245020a0c7a3f9d23302750be6252913683eb0e24206413b827657740bf8c2b182e2e240bac47b21d104eeaee88dd2bba46ecaee813b2bca112c06a847d093212dc441882903ea05c4442880f28ca07a209dc1752bba325424e817f027631da0bad44d2bba04b417c80d50fe605d432c87bb021e16a4a838cb282eb2d5c21a8271038251049c684650f0e1e743e587c92aaa248a09dc0d508fa45343e88721123e248c414880f0fe223ec9d281f502761d24312817511aa16523f9c7f316f257748ddc47d21d22faa3f9d5dd0fe623760bf8ba708f243a45de47f38fe60354096810f26e9203629586e111b91fceaf195c52bba0be4a2684ab2bca1fcc33191bb2bc204544068cb68fe7112c0968cb90fe61ddc3d894730b564a34ac48cacabc70be4ae295dd095657949d9844b08fa05fc09695e30fe61ddcaec9473057e16ac7708f0f2bcf0e8400455e588fa5792af0c6590eee16e43e083f387e6178289ec65922791fce3f9944d88fa43a23f9cc95197232dc24e878d289a1fcc3e955c5825a571408780d526eb04b49ba55bb85a256ec16b55c585f25774138847d2bbe571420a95e12bcb43a45ab55e1838251049c682312bc1578e8748c76abc311943cbc79710b5577e8748a46abbb1f5c17c848528762c549a7c4a3269d44f639687750f81216e32c84cf0f8a1c9c396913c85f30be4604885b1856125c0bf8c17171211ec87355db88ca1032aecc7770f6d575e3bb87c085f3216c0bf82f9174e31dc61f847d2ba90be642d847905f22e645de95d5893e574ea7d84b683a712a40e942f988f20be48748c5485f3035416e849f05f2574648f9428ab9f05dc5b355cb825a111c1b7485b90b6572c5ea485b90b6572c5bc55cd8e2e1c8c2678bc690b705fc06a95cb17ba2f6416e849f05f2216aae5c4470fae5726242955e85f311f40f58829117a204c0fa839905f1571e38482d6aa5f54bc7ed55c5886a)) (q (ReplayFast.packedGroup 6 0x425c857852d1abd554e36584fca9371b2ca4d553f9bae362c0978cfeaa3f01d402380b4a913011ca7b43bd877a5222a8acc1915924eb45d44fd38d660a7c7c4c0692841348e7c48fd3052a0a846914fd39a2a0a6c79c4f899f1235a41498fd2a5df199497784d114e551b6243804f00a651b2a83c46d08ce0f52a81c41503cd530e0e1860ca95701dc03c9552a9470a4474d5499a25e530c2375437916219b2a1ac0fd286d0fb624d83eca7b318c40b753a1803252629abc65721554bfe9ea912729794b769a3885190a250a2955c0a92741492e32a95d6a43f127423c95f8a3c708d470851ad814e4d7492a858aa2c745ec0f45113846a3d4a87fc3792ac543ae11a8c769d03071413e840e9ba3495483182029b9711bc1fb834a97c310d4138800b1fb52036019880c97bb444c5f08bdd082e2faa6d6c6570bc52196080818d0405217ea8a8de890a7478c69647b59372086c5214781937a086c52347699b0a33ec0978dd08eaf46b412d86cd0f851d4e008953e8e8b340ca9d46c9808e02c22b5c291001114561c7846e868b1cbc3ba87c28617097402881e885072e9c10d8c7684f70e841cf8e3a82731d5c1c74137822e4b7a098c131268a1c5c99b8136826304dc24c812d0262123c989813909564d5c2d4914d217e1c5c1a287530f8d04e609c8137043604c413d8b990436123c141910917661264185959928790c2e24c92dd174e105c2598881110a43bc3e688fb22c61e1c3a38bcd0e2e1f1c3189256850718bca9287c6826304dc09c821b137226f4098827b093204b45c49331050645343e887172b9a1c8c493848b178e1fd45d3865909661f0420b841d17662de46e58e80850704c4ae7427b826e126409c81312bd2134209bc27b026e4d148a9830b091e4e7c9c08283077611bc2558131148e09ec09b93450e524e7c3648a430cba4604354915327020a0c3da939518ee32541bc80ef279e06040158c5504c650d45f59113076232e428a87950c210ec624e878d22c6487c1f6428384f604dc8a980ef0262290c52393cf27021ed40c0802b268a1ca49cf86c90cba071421b918128ce1aa4141840e826f04c413d93131966123c09c84d1177a07ac06b86490762325424e813709564ecc2ac8cb922c6247c44e88750ad616c438b8cb70caa1f1a09bc131027209ec2688bbd18aa123c9898cb301ae19241d88c95093a290c5239137196e04dc2588c770f02110c3bc943d0f8a1c5c39486310c5e1d148b18cb903865564306951f0c1d1d1649188fb2aae1d12258c47b21d504de24e8827105a43bc42c880f22c632e40e193b5022a0cc409b826101062fac209c44b03cd0ec69db9109022a18bc3e387172676492c96f427b826230ac1d8849110be454c066938102e2104c64a87b5272a31dc1d58beb03024e7c3b48c5507764f1c9a286c9279e290c523844b04f61ccc17384b08f6b04c45ab4769893a1d743da877918ed104e1d881311486291c20987690f2f4e040c095e5276d1da6615812d18aa0dc416e885288270ec40988a43148e04b42549153273e197424891370ef2215c010801b03960e24a2b954b042211bc3cb834708250ec60988c2b027204b42688bbd0ed207ac23e886509564ecc65c8dad192a12748b1891f124620a445e886311f643fc2458c7725660de48758cb707624aac17e823517d54aae22583b129de5762875c64721d50ec623e87170e460bc465986590f821d743bb83b102ee32da87fc13102721344432812d0ed236b4615885f2b6d36b661593b721fe119424590b918ee0dd45f58235086e51041a48dad29563d3287fd1090c5e30ac5218a470f8e1f146e58e8117d61de463b935d046a366c97f80089d030704219950304e24e343cf95ba9b974edc0e08375067a10ccae0840f299a1e7c051950703bd21960988c2b177a11f40f58769027213440968c5506e2127c16e8853192a4f6442f8463276632e4245950118ed217e38b8723099e32ca429cc55093e07049db93bb022a32e4199873b10be3a0487c88a90bf2166a3dac47906f20b749a3884f10a643bc42c88650fa60cbc1f083ae826350ec0989197090a2cd4252849f099a0d8c95590fe8263572409887b5090a128c26694a327024e7c21883bb08de44dc19c885702c608423dac12d2aaa10b41b74131827257242428b25094a1334ae5835d162a58249558b4d087a44dc5a190c7034a1ed411a83ab0262372c1a28e1aac131c5c39184cf16c5572e24284a5099a572cae456078caa1782b02c91f0b6221d2b01c475266557fe08a93b6abd7196c0c695eaab8306ecae055f7a202517aae7c12d06e240daad5c49d24f543fe5a68b35162a098487f50f7a1ee0cc2a80c2dd2b7952e6ad588f8a91f071ca29c06f03cd4de624694b8a6bf438c642413982724c4c096948aa6b7195c246810128a54a469489554a6af04b4a4847b5ab9e2c0a09cc1390f6a04b4256948e827305fc09c8c7702fe50ec5a15245846a3ac219ad379099504e63da817f025a04e419a8beb06ea30ac11a935f0e2e4d1219ac7b502fe120c19a9345218e1c5c9ad8eb1046a564461043358f6a57fc2519357162904e63da817f025a04e4922837518561da411a8334a48b04e40bf812d2c062e242429137186605dc9558c21083257dc3ae87c50cb24914a80810f089206946bf56038f6a) (q (ReplayFast.packedGroup 6 0x41fc291909c9b6b0f64a9c4d9f98662f4434482370d8a1b1c3d3879f0f46597c802852320a6338667090ac8d0f1d9434391b498671b9460787050c012f466078bd118661e8c8534c338f461e9c82e87a30f3e303c8138d9f186643326cfc14f216930ce3d186c70e0e598c3448c0f0dca1b148458c33106e1cf48138f9300820dcc1938d7311ce0f64a9c8fd898671e8c3cf87a70d8e1b14344908b18663e4c0208ff324b6408a619cc0f0d121b043638c33029e052400490b1047a36e2619c7a30d8e1b1438396630d12422c1ba82ed283e3e4a607c6c50f46303c84587a3181e35c43d187a70e0a08dc607905d0d121c1c363879f006a149c7c990cd1ae60f64b344c0f8d1208dc38386c50d8e1c1435587a70f3e1e8c6078c331af6346c6a08ce18082173c1d0966124b530ce3d1879f0f4e1aac38286c70d8a1c1c11b86891a9e303e29585311eda42548238033074208fc6b98837107a0f6439e89030ec21a1c83b851d25b23f0c8da8e8a97df480411f4bed9d3a3ad41498cfc97a31c1493048f380820902448c14f0b551f0603a919c8e4b3fbc2e78fe28d1308dcb3187070d8a1b0436387050f4e1e7c3d19345287a492c1a2913d0f82193c3448725112223cc5e8841d1ea92f465d38c8501be13943918db520fa47f47fe48f38c36424485a90271f26569c17b91fd0b5a053c670489191222e8c64080df0e46371c85e91fd2061224620e82351ec51c963928b851866304c10f841d1ddd1c963928c2f1822186c20e905c8e4b1394392841d182e186c845472589ca169482046898d1230346138c2b184a186c272908720860e847b446898d1231cc65782350e463e5a344c6890e4631c411a933e8d131a242728c71196608d430d8f8a8d13420c7b5861b21d508deb3187070d821b1c382879f0f4608dc5f19345287a492c1a287c3227a2ed46378ca91846329c0bb823501be1c8c70c91f11b3d08de38386c50d821c143cf87a3046e492c1a2913d17de2f44b388bec846f1e8c3cf87a70e0a1b043628c0f083a59b43d1879f0f4e1c1436386c10d8a303c20e8f630f461e7c38286c10d8a303c20e8237046a598c38386c50d821b1c35587a70f3e1e8c836904720ca3fcc9918891112623cc481875f0d121c942b28db32cca0d148fe4f55846a31e67af8f550b9e3d6a607d43d24960d1489e8c7b181e31e4b38c723212159be20d8b0ca9bb437410f94dcacdb54cc82e566b91b219b2b34d0a70a3a4b6474a83df1fb154cea99906c9a97148c2988d4aa1ab50dc9964d4b9a8218048294d119a960e8469c4d0f9a1e148c68846398c7218cc2f05091a1224352b33c6530bc1599600490c10742415a7eed0651f2e0a447ee55a79f260a7482e50c98036569a848d0c90b9e4242b31c79f0d821e8cb2e5661a4021a02b2fcf790a463db2b2ec4850f85596e008800f014a458a266c4850fb213329b9c7d726e559563bc9634ac4319b43a388fb11b509de321965515121264acc965b082a190cb10863f151e595454486652b3a3ae4542846508c6107420b8a7f150e299c88490b904ee070431b954b0275596e32196210c7e2a3c3bb851b15025954544965988ea595e24c9332acab190c31f95f3151d594e20b84b2abe71f5caf95651846a0022924c72724911dfe396877f0f91488e16e92232851593e23d81f8ab8301e49ed5575891e55d20fbc64903ed51ce2259472a717195c9c552a985424aa21a2c48f0689543621995c0a9eb10fca8653dd830a53d29e6c03d27994b0624093dc854b01b415252b389364b02033c49d256500de03380368d6b134c35a564d8912537ca7c83d4ac972d3c30d8b52ac93127462047998f32182ab23cea10cd55916588861b161950260e4928a94974fc4a0485549493590c52586151491546e221951aac87186430d8a5aa347060c8d14deb9a563e8414b8fe29acb35940998deaac8305c40ef563f995258f630a8caaac7700640078108a9371614a4d4bf5880e182a38ac6410c7e2fd2174c2e90e292fe65fc8bef0c2a2fc25fcc61b0c322fe2a36d46d09fd354e8408d52ac7311dc8ca4d539a8e354c6b456378c7218cc2f2563589161f22a1bd43712495116a22866cac67186465a563188d2085ab17c46908c60f3ab16c499232958ae01080130219587e0b381a2a9c708acb0f431d890e0c74a718320ac5319743e4562789323adab12d2fd2421481623f9204ac47031c23754a988da0e0ca5454878912521a739c5bd1ce5588632186411519586e67d8ed105363aca3b9c3870ee54e7618c939ca13f537c1035081ac364204293909eac3f08bc18e561dac36351c6a9c5251aa5586e296853320e15866320863f195d468e2e091a2ac2f190431f8ae2ac2b1974a5356138d861b1c1e75611843a2bbab07c6c52545583610e8ac8ac172d4c30a8b54ac13517c64855f98c86190431f8bc2a8db0154a3643b9890e0ee2529c6410c7e294aaf4c48b27821f22429c8531d99579622181e8abb31224a7c83d1079e08aca6f55d7845608b416a55cf887e065c86d55c984565722ae6c0f9005539ce1c28e72a3470e148d1520f989e2e3c2c08ab08ee71dcc9074a8b95162b4c10e8bb49517088410f8a8a9533573454c821d16e15736110821f14fd572e24383d0a813502428254cb8096532aae4c22d059d56ee41493d4aaaf) (ReplayFast.packedGroup 6 0xec2b240058be2001419d4ce18b9e3e1a662c3d90bda50ba619c06126212b7e028926891bf053c05c48cd852e481a436c4d125de29f2071c74d01c50f0602883c08a2f145c963486b8d5a23522efc0550bbd15962b291ec90bf14cc94d483b8f2a182a155c073008e0aac05a481b8d62149491848058b9e1aec3b248038be21b743c740e38746038a3e0c4c506d91a1e67b82a105363a6230fc21b0b011816245864f2671180633084a50429108e01a86b72645107e1489294846f01c402292cc81931e8c6a0823701920b2c15c8fb081931e8c06482371a82107c21182b31fb214c469345039006217c6ae44239a821e8c0648237083e237c69b441f9f860acc80242378f461e7c11d8d4101920a3c29086e5046e425480282cb281a200c6a78f6d20ee00cc28e8d7307be3a2a11bc7a30f3e08ec6a080c9046e14842988523083e14746ae82cb17a1107e3d1879f0476350406482370a62108c20f82c5057e34da211c7a30f3e08ec6a080c9046e148c29890ad21821f046bd441f8f461e7c11d8d41019208dc291828f0b9e108c30f8e8d0742107a211c7a30f3e08ec6a080c9046e173c298828f08460e8420f8cf505963a12211c7a30a421b943008d1a846f0a3c29086e5211643340bd88031ae2429c01a851d1d2a0f7c46f8d73281a3e4a0bdc2cb204d03266a087a3019205ec7e882b924ce33820bdc0c91a821e8c0bd8ce1059640720bdc7a30f3e0324860817b0a4214747488d41051e08ec11b86e5001208ac93e851f0b8a107c1d18e4f24c6136c3c8860508461aa220fc3df083e21ac281873d119905ee11d87a30192148428e8e9107be3504147823707421af40bd92a30b8a107c281c86d10d6482c39e86868847156c33e417b805a35ca064c521019205ec06485210dca509a0bdc0e5046e1e7c37292a30a0215dc2b6867d1a950396302928c819349d46a087a301920b2c6d780c91a820b2c3d18db51f6203246a082c505961e8c07280391ea5039611b8521019201249518dd50ac649d49f28d41058a0b2c3d1879f04760a3c0bd903b063e0e8492d8d73107620f41ef8805233e108c8188e8505ee01c476d8503025a051407280bf1bc9140e059951b27222a8410d8b7c82f7350416282cb026b1e8c7a940c981921e8c93a85031a8236d40bd87a30f3e359c6a0823b005e017c1478adf0a56206c04481351e0d2b7e017828f1036022409a8f1c903700bc14787f9234a496c61982bf1b3d140e6e1852b1b6d05ee7ec852b1f9d039e09685a681931e8c3cf8d67046e08ec6a08db524ea0a3c29086e51ae233946938d5d1a6e503461983a10d7a00e46dc823f07b60f741ef8837107620f467a873d100a206c8cf890311ce108c07380c90a0217140298cf302f607c468540e7807233142b185791aea0bdc56f80bf06520394073821b08ee140a56fc56d19ce371c679805315be4a8a6e3c5d30d0136e68ee886e9b6b0ae41598d371b3f404c29590269acf43346bd852b2159350629082370dca1c2a670cd67216a14ac84e4c339a363e4c2958f78981f0e7c1d08e5c97a3409c80985232009237e298902690bf41dc29890a69007200c6b885272115200e291852b1a9d187eb2f8f9284db0a447d8423b846e1b9430f85210e16187c290823b0f4e1e7c3d1906d20ba08dc147826d00a6015402780491c923d8c6a093cd0a5620fc829926b0a3a217c9738e8884db0a3c29086e510063504295905720a609b4a0c91f91b66217c8328de9005e016c04487f9234a08f46cf461f84761e9c3d182370dca187c6a088030a8e1c2a401c2cb1fe5187e11d87a30f4e1b946198db30c3e303c341461f8f461e9c82e88df1d12200c82985f304761e7c83682370ffa464c5e8861e98671e8c3d38c330475200e3d187a70476200c619885f8106217c8fc905690071e8c3d3823b0f3e020c46f8e890a723384937856300ba08dc372905704da50648fc8db320ca37a401780bf01161fe440180e505ee367e7b1940d1fe5352e879926299c341b4029805507a607947248f6307522cea46fc23b0f4e1e8c46f90530a7214725e8c5c50ba6392402992a30a86415a46fc7a30f4e2f4446f8fba97a31e9c3d1840705663fca46fc23b0f4e1e8c46f87f90fee469439e8bd11b6630ce93a905697a31e9c3d18ff304761e8c3d386e517a2303e1478ea320ad2f46473832720ae41a42a18f91281a419411e8f6291bf018446f8eee8d570afc35548dfa0ae49d46d98893805e04d4045423b8f4e1e8c7f987a30f4e08ec82b46ab861e52b211dc7a30f4e411c82e879f20da1aac6a092b5112e200401a823b046e1b94449870b051e0acc7dd805f011d224e3d187a7208e41743cf906d0d56350495a8893232608eca99853d0e12414c30f8d4100c24ad444b8801111a1cf42f98e89080e3eec37088df1ec6350401a808b025a2f441ba836f1f2a128c9b24bd19a820c3c6d981351ddd237e01a829311be09ac04682ed064e04b41b746ab8f461e9c11b86e51fe6415c2a493028d131b84901423b8f4e1e8c823905d0dca14846a542378f4e1e8c362823717a230cc11d90530a46411a11dcc331b3e2f446078689046e598c38386c50d8e1aac3cf86e50f46597c6dc814f06e60dd419382ed0476148c670423ba0ee42541d0823b106e20f439e919f11ce107c6da8fc29b73)))) (q (q (ReplayFast.packedGroup 6 0x96c14586fb0512291c69c84dd09b600ec527854b0aa2053c4a8821b1c091bee349801704b60a2452389d7051634e426e84db0dfa1bec527854b0aa2053c79b8951043604c47018dff1bde1eac69b8f868517275c69c869b09ba007c7088e3313fa38dc14a82a11c4233ac14592d7254a38f46f885f9251629924fecd3909b638c43d68e3b0bce38d42e78a5e851307bc69c869b0052007c00b8da71b5a27f46e38dc30892111c21881a113ae0a246318a269b87371c26284c11b5a27f46d38a1908f607bc0f58d390d421a6c3498dc29b8f1f5c349869b0d424c942428dad13fa369c50c847b03de07ac69c8dc38052005c098873912a20da41b389d704b627b411a82dd1c364acc0d08e53144d36b63eb8dad1b4e28640f78d390d2600a400b9197017627b412e8449088e06848f189d69b5b0d8409889509b4f12943b14da58e664d126bfc4db09c236b269ccd39131d082e248820a9aeb289c4eb81c11ae702a40ef4d6b8cb64dfa6b4c77909160f426adc26113f9356626f84db0e6203fc8b04d55889207a269cc03b149e05c430b943b14be4e044de81771432110c6958d391af535363d781309a93198ca614d398076293c3c081e901562542695c0ab03d1348689381f8912325f400b80251a4204444488d7e9a43263c10e821f125a4b044ba4bd1894a4d824d0c44104860f4a466c97d1123037c4b047cf893e591a339c9a128be26da338c673147e18f41568a470ce21964518866711ae195451b85b10cba269c0f5931e8ce719c41568a470c7a18bc26e84e10c1619cc3c38a1f093a4ca43e74671855a291c32a8a370c5e1374270861512ea530c51f443b8b6228fa166c2c504b50ae61ac915e855b193c6ba417b894a4ae2049c43b240900ee049803b057205ec26d8521055a23347fb42b98a420ae46908bd08573024c338852900762f4415685210d361a4c26d814f02960b347fd87a90f4640046d290030e160a3c16282b91e823e8401c8d38859b0ab40a780930ce214a401d84db059a053c26d8fe2859b0b347fd4671807619c4156889109ba136c0a78ff4912314845e88d210ce3136c01d84dd0a420ab4049817b119a3fd201dc03b012614bc2918bd1055a148426e88cd213219c444848cd8d361a4c981403b80762f4404985230a421374690900680772f4404985230a5e0ab4290869b0d26137446690070296402c6d3803b0e161ea414782c505721e8c8078f431f4634e480848cd812614bc29184dd1fca402c166c2ad059a23325e8cbd10126233426d8d2a97a3024c15684dd09b62f441658d2b9a56148c294908c9a57137426d90770a5e42a2292c6610ca219da281d00b0a5e3fd20bdc4dd09b641bc294907a8127024c28182ad02f61492049c503055a149416682b9058a0b2c695828f09b61ea43d18ff91fd23d1c7d39023204a01040368dc30125149669585252ac24312292c52509b655848424d4589564eca69dc62f040d34ae26e8d2b212d34e61f08d729a57137415685212012053c8538d218ce216aa281c017003e148415680b509ba136c46685032012053c84b45038a06053c80f8d1f8a4a3fe2466c5210d361a4c3854503a0f2149485742ad8a421a6c34984dd09b60ab4688870b09b613741568d11119a140c69082ad09ba136c8258527208523361478d2109b613741568d110a421a6c69585271a72422469d82b3281a3efc7b488cd006621148d2925b1a3e421a69dcd21055a34ac29384db1ff134e615684db09ba03246884d2b89b613741568d110192136c26e82ad1a2234846958d1f214534ae26e8d21214a0ab426d9071006a1a6c6888521051e4024159940d1f8e3dc46e188cc9a430ab429585310d421a6c26e84db0e6a41d2281c7af0a053446840852b0a6a14c483948058a4614a46a446178eee185a156c4dd09b60ab4402961d1a3e35a2687c57f22a520161568d1109b61374291852f1a3e3552156c69b055a1a846b5461789b61384b0342ad9a8a136c27082ad2c0e185a156c4dd1a22148c2978d551ab2136c27082ad0bc218bc064860a855b1a4c34d852109ba3444291852f1aaa1c2c2e789830896502469d8a21055a34ac51b42ad851e1374291852f1aaa136c20b80c91ab61d341f088051a420ab46874d2b9a22173ca2e89828c2f590c532861714bd347e3d485029a23136c69584db1a8e137434d85211a8614a46a4940d1a1e1a4c38582b31a3e0b2469c828f0a0603243d48d4d1a220f846dc4d5f8a5e35526a2cd5f1a8a136c26e8dc69abf136c26e8d5f1b8f19c42814d6b8e6a35aa6afcd5f09ba136c83c8527212d1e663c392568ce7137427087988ce3137c27086710ce618ea6e1d10324b5359e44a88029a8b359c26e84db1a8a36de2918d509acf14c46b34db58b9a21e26d7c4dd09b61c2405785509b3f126425a4d7b92a205fc50c4d758cc244826b8c8312885359e26e84db0a5641ba6aec043295d130e1fc84c28e1b1c34388835097df1a349f548058d7a01045f788049a9f01cc9724089825e022241cc061006620e26a5c1db2a75159635b85649a4f349c7844d419a82398c2fa8f049a8317cc2f88e6a9a6f34dc6fe85cf1c1534de2e985d11df1349e78585291df9346e02093229a1749f42e2833a99eb01b43a692a7241a1d92679c0712825339e193916a99cb14fc0a7951e8acb) (q (ReplayFast.packedGroup 6 0x94014893114b6284c31f849908e636bc33689d311c21074a414931802e0ab400f86fb0d4a4e5401280291262283c24c84731b5e273c20e84b5110243bc9968a210be210dc7714931804a558430a8f168d4b0094ab08a491e2d00961568025003d137e33384dbaba6235a01dd5b10df244fa012c03b09be248c49288fb1162009400b80ab09ba136c2a884e18df21d22012c0170df6137c01286a52706294c524866689bf00a411080250d4a005c4a386fb0c7e252c994803bab6200a2012c029004a00ec156801f127e0884498403b89be00a4156801f043e00ec4d544df8052005c26e84e1055a007c10f8d49136e00a4ad889251162185c156801f09be35644d940298052005c4d380ab004a137426d84e11a9228fc2a886f922821e3450f8437146f07040f34a2d85be1a824d3c025007628b2338c125276d00a60148025002e136c27082ad0ce2007c9c58a370df618fc51f86150b62199c46c88db051a23ec9c0849102e217643ae94d70f911a96352801692eb18fc4abc6670877235c87787ca805300944d38029127e356a014c2ad003e00a4ab08f168053009400b86fb147e185469b40179ab610ec4ab8017005225d4244865d2a4a1f22014c779002f00a400b8617034e4e0269bc617146d25d601289749a1f52f452cc887116219ba518cea10cdd2826321866b2272265221dc02512ea009421d893f2a5125de23b864322ad254616f835b06a11a8625590d0887700ec21d4693a65250a2272c66309d910ee6ad84e5004a1a4c516843b2ac23c3221dc0252ac216845188ccb0c82516c2ac8eb711ae21e430b8a59146e4eec21d469389ca25dcb13861709bf294c26f89dc89cb0ab400f895112ee19744a884df0052005c855938109ca185c0d344e58d421a4c27244df8b42137a4cac4771b3d2546012895112e90a261b388dc804b0a2401289838fae4b02144c2890fae4c4c012497d8fae4c4a144c289055a55846314289a8760094156801f051225ae3eb929092c3127c75b492d89460d648a3489181f60c6a012c2ad003e50ec687802512c2255c9d5892c851328244ab40259a1e50ec4ab80252be650ec15689831a1e00a400b81a3094a369414487630fae16844b5817711210096af98da5004a16846cc48cd86c257ea144c03b12ed0096687943b051225f400b802502221a8434987330052068c26d8995119a381c9f98ef4919b1a843498733132a23346c849958e462582144c2ad003e343c35086930e662774a1d866911b220a46ba8017004a044435086930e66558412e82891a6e0cd44ca4d758fae50f269bd5091305343e35086930cba34dc32e8d0f26e527f61ae89fc9a1f343c6d248f591ea35d41488fa89443296ca2f8a209aff0cf46bf43359b263aac17b8f2281770cd405d4de5893e488a6e3c485242d2f4623f8bd09b871f5c96d4da5aac21f5c85f4999a85226626ccc03b287625da6bfd5db226135ee24f811724e135d67cf82951fd5356e156801e9ab318543334d4d824a074a69cc8b11e01201e217880694b3126424e8a1e94ab127475b4a4f846a366a276c12509d9286624088dc89bf137c26d8a18927f087410f893e948f07cc8fb8268944f1f5c94b4a198cb635ea504c21d125927f624184c693db02ac2d249e9886a4e324eec6430c7e26ca4ebc8a511b522ae4558666937b56ec46c498f81be36624a8c21f12ad1e0631785e8851328244ee93d51339007e00f8a47051226f44fe801f0fae291a34dc7790fae4e7a00fc01f131d13963999654851712a40e09234803f1394256828b14324e543c08951137a11dc221877914b21a6c014801f002e009401d8a4f015636bc4f481e713ae29540e089ed144e530496b8fef1f6e0d6c6ad4a658efa51da52fd43525c2369252cc98f0df6299469c865514be16c427284ad051628649ca878112a218bc8848a27137a005c0148025003e29646ac8a550c9207ac9c4945e9a7313941458a19131e4e544de80170052009400f84ad0f02254452c8d5914aa192437d8a6503d644849868a5f0ab25814ad84a59851628644c79395137a11dc3ae89ed14b21964a92963493db27b437d8a65272a26f469c86a10d26158c32480df0e6607f4b1a88270c5e43bc884945f144d27a605585a11b851a960c88d7e8517263c14591530052007c00b80250d4a4b8407e89ed270a2952352c03b149e36bc4eb841d05164e0425689510d4a07746a693f08d4b275c8a986a10d361a4c3528d7513d2041cab085a920a935d600b83910d26096c176823506ea3cfa37dc4dd09c23522145c4ad09ca1e044a8898f07221bec1458415083a105c6ba428b937a34e414595611c85370e26e84db007615345274d7b81fa16224fec131268a370c4a844e589ca291cab087d71e5513964fe89bd09ca1a8434d86930d4a11cc23a8d7b25c227a26d6d2e11b59370e350869326a24b843994d378e664dca272c9fd137a124432e8d370d421a4c014801f002e136c012861714be4b848a989ed01fa29543998723268a1f2477a8ed30f5213940a4814d0aaa293a6d6d3830e6534de4a881310fae577a631c5a91e1927f61449529148d0a2e0f78029002e0a2c37d84430c2e068a37dc029002e136c27081a90eee581a145c28b0886263a145c28b0896263a145c69b0d4234e414587af0e6a3962145c693002e) (ReplayFast.packedGroup 6 0xfac351869d065237841a18de68d6b258c23d86b5101a1e1c3e6888123dd2036115880d1c8e3d840bb83a912fe1ddc835480d8f1a0fa44c28df302ee46ec4bf46b5845a08ac7118f3302ee0ea44bf8fb70f3a3ee48dd878d130919ee4a9847f004e00541e481a1226e25fc0bb8e4888ff0f2423f84c1894a44ba23fc967082e25c21e4c015004e08c411583cf079a1df40d1415b8b3e19ea003c12d045a005400e82310456008c1ec800702b60a3c26083c90eba1ad42548409101a0f3c6f883d308fe04240eb8d811b0602cc35e85211b0a0b2c1b88d8f064e1b6c523480d8952001c096880d002a008c3df912f02121214a34480d82b613044068231045a1ad4a20812d002a00740598a7505a215247664a7593b60d748de8a02901b04b400a80230456001c26083c9101a042425487be901b36041d08d868d6b0f24260815b000e04b4115822d059e0b543ae828f002a08c401187090d6a0dc419384a7289e102c28e87a3101a4e7c084480d845a08ac6c08d831b0e363466f880d1b111ad61168015046208ac01183d90942102c20487a30a3a4a5c24181091b02360c6c38d89074236e21e4c4a90d6a13040ad8007025a08b400a822f0462008c1ec840b08121efc084846f1b0e08ac6c0828f002a1e7caeb8d8f101635f41e481d724a1202e1cf91c710151efe118822f092211ba35aced7025a005401180071b2a042435a849117da44ba260c43502b713040ad87bf038225623dfc22d046250fa260c15b000e04b400a8023098204243df86b506e91efe7e88ec6898308b41158d811b060a446c3415b82b610dc4ac415b825a10c41ec837502b5001e3df800701aa33ec260812d003a008c0959601132e29d408b8dd28f7f129c3df800694eb10d47e747bf81aa03348a9912f08e21214134d0e91345001e26089bf086a12a40038cfb025a44bc763848506e1001e1158cfb1d3a00e41168eb5098226fc34e86950d4e08c41ec8327094e513c53a840b000e21148d2823d23ce3b9c35e87bf1dd5001e437826904ce3b7c36d80070a3a3b942a08cfc9fb312148974fc7815e54f2769ced305ee3a6a67dccfb095208bc118846f09223f1a67dc415045a08c4a204bed894e0dc2260cfeb09811ad62508483225d130635a828f025a08b400a801d046208ac2608fd917d91306254828f025a44bc26083748d6b04b41ec8ec702b708b4759822b1d3608b48f4828f002a00741498cfb1e6e02d4058815b238a3984767852103ba3b2c76480690be637e435f86b49fd70a3c096822d002a0074118822b082a55047ecd44101613f46116822b29463aca7e7c9bf01aa26427e3c95301aa2572122c0a3048a0b3a7e1c271239529261a88a4906953efe0bf8ae09b6f3444aab8db71a8720146a14fbb86a256146724fa994ca147ca8d4f1d8032003c78e4fa1870610a41e84f978e6252022d1c6610b453e2e284859a9ef30b9c9244f6d8c3219ba7b5c4ab024a08427b4c4ab1ddd3d8e27185070aa13d5632f87d50ced3c7633082630246084a21cc4a306ba10e2334c4830ca23c94334820693fb111c4fe4f0b8b8207343074f078042006c6f846698c023a34a194301892219740cd8300862718542d8866906261762014c2df00513bf616f895106b600a61a5912b00520c6a77cc7171d71348638b959c932b11dc69089949deb17949fd85e09ddf19840898017042918a638b93728bf718a42fd4ea1810e10142a5431787f6524a184c309062e11ba74ac3e307be3eba73bce8307c239da748c1311299026e052809b0055176e358805f0536176c42f4e8d8182012c00b4e8b842e3a2623182089cbb11fc9b54a3f8d2e10ac1c186990d1a28fa727c64f0cc212441038f25279e044c10a80c1002d38ee2479181068a1f1c39486a89a371afc2e88d1a9c6701ec8c84e31893248542ff4e1b8c7e19aa70cc5b10bf5168e32685a30cf1381e24294069c0b06ec0e28672919323242fc83be92271bbc19f84c3050d1586027949b0a0a1b3c3e440c58e1e03142b04017802e244a6ffc0172cb537f600b909e9be3005caec4def802e59326f4c0172bd136be00b94f89b4b005c8b14d99802e52626c8c0172995356e00b94de9a93005cabd4263802e098a42dc01710b51e5e00b87969a6f005ca5948d3802e234a672c017299929d600b911a94b7005ca684a53802e5152524c01727e928fe00b94709443005ca334a1f802e4f2a509c01722f5283e00b93c093bb005c8be42c3802e0b0a4e9c0172631273e00b92088edf005c3b746a9802e1aa2015c017005526de36d805f053a00cc04786b324ed26ce0a294f6913301d444c44eb854e13aa4d5c2bd19c90b3602382cc934f29d45a743ff82c6075c02283fe933b105cac549998c9604ea4a3c0170f0e0f8420589ff128d252e3d483ce928f1c0c95d493f80c214ac5ed49318742281a47fc04500e2075c059416b82ce05ac23182068df711b423383cc8d4b08d417e4673802e03b4ae64617802e03d447f44dd96222c5430a8b12855b582c5ab4029802e1b349fa40258e462e2200fc4732635005e30b80170df60ab400f84dd13ba0094014866d11ae43bc24c932d0f0e1a943398999038210dc8d5899d08e64652352c025055a007c26e89dd0cda00a447087f50932528226ec0252ac213747818017055a007c37d86a5272a))) (q (ReplayFast.packedGroup 6 0x360c35a87b50d461a741178231097e1ce466f848f08de12a45254cdf825a0dc476a4cdb8c863ada664c6430bd711dcb1644bf94661ad46c187b5045e08c44cb85eb097e11ba2f5cd8313461ad43da8997092e04b4238848f091612dc1b880071326266c4418cc921fe17aa525cd830d6a1ed45198643286e190c525849914aa286a526c47702ee5372525c643285258e44f84a338d6a360c3da89b92a52290a3dac7b5025a08849d14a0b8cb25952503d44713e127de23b94dc8d0b4d1434249f58c864ea24f7c9a3275627824efca330c3628a24d7c99f01aa277a4d4c82911b2516a2c0c47b0b0120364068a03083627fa4c5c7d5148605fc9ba8a1491971efc2498eb7092218fc4658eb912c71c5ca2348cb8f7e129451984910cba125c465863f2852511c49387170fea3ae4b2a84b708e6282a465c4971d6d1d9e255849308c627e43b3919508e627bc9ca89628ecf18fc32089f7119627d238ac731064512fe2498463288e3adc38b86430c7e3ae44d743a7897e118c117822b06ca1d9c19180fb0292053407f87d508c61a7434a822d002a0074013822b00463ae428283a70e2a1a1c525918f1b6e28a4526821f13511c564e3899113aa1c544a3c21f2c4d0e9e11587af0f5258bc1d34941845a08ac7608eab052a3c7a498c43725a11d9e38b849322991baea14826121ed0f2638b933713450b4e06684b085a3109c7e1427b845a08c421b944081930a3c34a822d002a0074118822b00460b4c225891905a25724384827b0722546c95183c91be258bc1e981d7081217ac6c687a3047603247a9903b200a336c81345eb802a008c084899f0ece24e4a8889de879308b411587a90f3e3ec47a98ff3207a40141f086bf008248a213dc2d30896246416887090d6a09ec3d180c91db63a44110894084f71ad4169844b12320b44ae4822d04f6075c2078d8d1272288c1108cde84f74e0435a82d3089624641688709051e08b4118822b079209ec0b886eb0f4617aca2087670f62105c5038fee8f63266c10f8a148ecf24e410d899e8dd71bac3d843c9845a08c43d4879f1db63ec47f98e91207a08841f09441127109ee169844b05a21c24115827b0f4608ec0648f53126240ea13dc2d30896246416895c9045a09ec0eb840f1b1a24e44cf821b19bd09ee16886a3045a1a9c118822b1c5e388471e8e1104f60f844a384a913fd0b4e16986b50ebe3b6c1e4895305a61ad43af87671dad254e3d487ab05a11d9e16986b50ebe009c00a81a11bf225fc2e2822b1d360a3c1d4966127991d7e4a9821f131517ae74d8ed71db23b3c6fc86bd0e9a174c1d4876727990f26169844109160f22169c015003a008c16984410ef237c2169cde11b1e374c2e28d890bd60a3c1168015003a08ac76d8ed71d361e943d786bd1db20b4c768874d01661d7c290920b27d137866c786571b1236e26e9cd8f0cae362435a89291b731a8c34a84910f923656a1a87329b1f009c42b4929925208844c54d89804e1ddc42b4d07aade27e25f6c22d045e12ac5f649db88e611d44ed4c0f8732558a4bfcd0712fd082e32e820a940f0ea479f46eb845608ec0648a07181e3d4a23fc6a30d3a1bac39b8027002a06841178231045611bc254847f1b1227fa6c6cd8d1b1e39dc73e4d8f87d23a547cf4d8d9fe23a54741426d845a08ac7a9826d1fe536267a68e39073e3fb26c3c3791bc9259e4b38d0c874f005401381a9074e07a44bf4d239e9e3eb41498d3297db04941a54a6184563d4a51dc7a30815259e14b8f308bab3cfc69482931f3d0e9e35a83a70baa28ec4b3899b142a087c6aa8a029477348c51d898b12a6087c6c34a3b889229845f68d890c2a07840e18a3a9b1333b4116822b1c2e0a4c7134bed8896264410f8bec947728ec10f89b494c310dc511837903c206b40e18a61082a4882691cd2303d2262a691cd23043e07a46c3c9711b0712947ec4d2383d2254a2eacd070baa07a2674c41706f248822eacd07074e1ad422584491b0e17544cd8a15043e280a2eac22d045605dc4dc8ce90baa348c3d78f928bab0ea42ea4ce98c2a07840e189b48bab35b41498fd6874f0e9c67485d50896341e6c189668bab0e9c6748695045a005411582d50e124a8c6838d891dd6175476e4d89873e3622683cead0baa3a7a674cd87045633a475685d31d4933a61168ce91d860a4c6834d87938605dc4c84ce9845a0ea42e989c31d7a0a4c68043a7845a08ac6fa8df71c1633a46c38959138626441d083a72a1237ec414843717da220cac589c49b0f08ac6fa8e0b1b0e10541d08d8983d2259a6c3ce0b045637d46fd844b088e10d44b3895312e225b41d395052a1133a66fa829319d1360e0bb89529b0343948f74d7d88e633de24c95dd26351a1e3438cf71d7e0a4c7534cfd835a488267dc21b21d1337e116822b000e3b6c7638eb31d361ea43d18ed727c23b62667c4ab06e12fb62258449138d29d6ac490b6948f1a7434a822d045623d479f8f9f0e160a4c0558d28930b112c48cc0a92b9117ae1168015003a08ac2f582d08d0b0054011810926261a12433cccf12323dc2406c419083a286a3e6c77721e51ad63ea867b8c9e516223fc47f0792259a260c813253911fe89784c112e212544a9847b03d60de423f8027002a0f240d0867b0956258c35a81ad041a47bc440886710e6) (q (ReplayFast.packedGroup 6 0xf4788814724ea365c4e6852b1e352736149805f011e1f943fb800d1a2600449f649af9db2268c6848293006601dc03d8e6b1e0a385478d49a380de050c16591c48fdb1fb478d43ff8dc201b41ff884511364c846628688932f3c6c37c85211df6265c782854b029e0b044cfcec5123b247479442c18db20a3c14a82991d5e3bb402382c11e6e3cb46708e6a932f14fc788483788c21b6440d811d11d238348f5892f084239aa230c6b1058e0af41588eed1d5e3b1441b87ed08c239ac70683ff11d51e4e03b807b1a810e2e3c9838b0819262e248962892ff084c108862f1d11145e01a851682e714c40b949538026003c0ea494d808e46da13ec4a705be0d2c13e848f129a56d44e9494d891e129c16f91cf1df925069d395089273105c4ca483780d220da49bc6151c3124d625189fc900b14ac402447f891611fa38ac48f0e291f3632a87cc925f011467949298cc63c2a48cc7bf1c9d23ce2408f829197004c78348b3856a353a1e0c1d907811dfe32c877e8d8f1afc479461f88ee187a2bac46b14b503162ba80c4859b1b1c166472b8e565212426c53f10992246aa891ae910b129c6e5486188f2540241bc29928411ffeaa9946c8f6b12246fe473788d252a2351c49b26d9114622895b88b33127c87c451d8922146c398810726f24a84a3541918eee12440c88eb907cf51d42f387ff04150f9624b86250b322184459845328fd0e6ea8d80a714c90d0e247873125890d06117823103e2430a19ac9c71322087c4ea433384c238b2194c48d11210bd639b939513b50bbe351869d03e20d0c01181f105de34140a78f0c85df008c0f883e7004607c479583a71b0603348a982ef13c20cd423e89a285df03348a9802303e21ed41158eab1e560e9c199829305de0bd4665849306510cce0f880231bb2051c786432986521cdc439432984563aac01981f10f6a0a4c795832905ea216401183a70926117422884b7110a23ec1f28dd906660d0409f89d91b260bdc1cd8743106e1cf48b543e580460f941f3c8cb1b250f96795822b1d560f94194c6b90d7a0f9c79142ef85de0ca44df835f13b10f961158eab00660a4c795839b07ca1d221cdc23d047e3c8c1cd83e78f723c9a1f2c6db00ca20dc41f873d24d64c8494383e707ca14842968f291cd21474781433583e20bd40118f2b074e332c1158eab1b06124c23189e1066a1ee479389191dd224a44e3835f13e20b74439839b0882280a494c7af12810cd601181f11e560e9c6c189e104560cd217ac0231e560e9c1158d830926118c44088f705ea12dc4f087470e2e0cd64658334923308c4115841507420f3c50142f584563aac6c180230d461a5448c89e108fa0bd44d18d951e452466011873722a6232e0a68f0c8f6b1a8c34e822d06863b0239bc47508ee264a23fc23104564d8a0f8cd830046051423f8737138e07c435a892883e3360c0a28737138e07c423180230d461a5432e92e1286a1ccc4a987c88e6f008c5f6814508fe360c39b81ef043e0ebc3da89188e6f1a8c34e873708c605140118695119626449709435137e1ccc4e68723205924a64c2875e9233360c01180c912321ad4970875e9197118c6c1802301924b841e494e28f6b1ad4225875e88ff1a8c34e802317da1cdc76a41f188c609a40a28d8300461ad40f88985138e26444ea821f1db507c689b86b504d2360c00a8027046208ac3af81a31c1e503c4bf414588c6360c0a282690d6a07c43af8eda83e31a74147869502961c2c011822d045602acab3414b845a29847d882952055051623180230d461a5423f81450cba4b84a1a8733246d0516115822d08fe1ebc8f487b51b06008c116822b1a6202ac0ee8145134628a437e8e3703e236ac0a58a74828b076c011841509261a8c34e822d086e2fb439b81450ece265ca75899e8ecf11dc10f8767096505163279213028a24523dac47f1b061ad4116822b0ebe1ebc8f4475f8ebe25c223fc4631b06008c1168231045623d43d483cf0d0a12a4406828f08c6291c23f46858cba4b846dc43af8d6a2752134c0230d461a5452f4023800e360c49d8023125e0ebc10f8268875f001c6c1893b004654a449740239b06008a134c6b51299008e003893b0f7e12a449c84ab126a4e040b884910cba50a448f8863266e1c5c3e4875d0ef212fc49b4007800e1efc2548d8304d2001c3df83af1406008c48f84ab285227c21d7c7791195008e43188cb0d6a360c1348a43000e12443df865d025a08b4013822b00460e441d78a2f28ae1a149a294e3095627c41b987770f561ea4a14885705aa24949cc80af13bd1a166c18269000e1ed43df43af9b0609a4465875d14360de41c88007270205c48a987bf025a438c4f08479075e20344e389290f6a1a12494cd83025a001c87188cb0f7e333c4a948cb84d2360c00387bf0cba12443e487b58e2e12ac5034269800e1efc35a812d04d224a411084ab09524e5450a89f9144611cc20b91ef0ecf341c44044bf882e0de4af8426984d204b435a8e911b06262a134c0070f7e09a423a80070f7e12ac35a88cb0ece2762134c49321cd001e6c186b5045e08c43da84bf095611bc23882690d6a360c3da822f097e12ac118846f091e001c2388a330c8627bc4d793a703f526be32189af092a465238ac22f04561c52525c7790a351ce62478322897f) (ReplayFast.packedGroup 6 0x21ec3f785fd007e38340b080510fc202f408c80171bb5024603a8ec5052e00cc77d8035199a1afc0d182a70ff21fdc8b691a50e7a47ac92e9431283e08fc92d864507260e74788809123f23c14473886f0d120b741ee85b10ab2164a048cf2d0d860bb40198efb24ba158ca1891eb0e7a01d47628ed90d7e08a42698ccd1bb63ca4048800d0aca0bc438e8d97029a56848ce8f050dc2239c34488e3065616c443e875082c316d40b09442854f01d476280331df6068c01a93e2847b20fc8d387eb24b9068e019823d1df501d60d18074847b14c478d4227923a3b62107ceed01131ebc7974085a81a3b6203ac6e900ea57049ed93af050d01d6794833f1db100de2a48f10806700dc79080331a1213bc76c406385963b6201bc0331a12089c031403380663abc03a8f211e521b8c76c82bf058900ce03a8f21010a3c1429c92671d8a00cc4d7919a806700dc03a8f21010a3c149338ec51db20a4c29c92731e5a1b9c0198f111d46022416483a11dd9021603a8f21010a0a3c14984bd1d89021603a8f21010a3b14788878b03470acc76c4085806e01d47908f1b0a56021401986c500a638547358f1124ea150c9f6856d1b2e4a8c006867d0d720bdc41c812f041e376a042c03700ea3c8436280530a02150c7884075855e3c1403a92a91d5d01d60d180631e3601d476282af1e0a1b642908085253e01f42e28f871cd5068e78880630a4215ec2bc8d97001a068c75781f385421f920d1c5770af6018c27a84f300ea3b14041803700a60214153801b00fa079c88881a280eb018c29080370db60a6c15480750ff21fdc8d291eb03e613cc78885370af615e478d8f051b2e0034210823d1cd60f0475741f380ea49ac477829b00c6148401b91191e5a1abc0f9407580be0a6c031852100ea3abc019808e80eb0aa403a803685530a6c03185211dda26dc76c8eaf05620aa46cb830f103a3c442bd814d253e493c08742b18db6018c29080370fee49ac39e88ef1ede39c47358f2d02c644649e390e30bbd0aa6017852127c502160428ed8854f0aa456f4085806e014c04282a305423bb44128eae810b0abc782803725523abc36982a7010a505c6cb800d005e21aa157c2b100c502fe14788f11db1018e03184150df200dc93987b280c700dc77680631d5e01d603a82bb1db1018e77680bf00c63b141578ed880c73bb41e180bf00c600dc9398f2d0d5e3b641638d090066017c27543c3817e3b641638d090a6a3c6a05fc53b1d8a02fc684857d00c60f0c78d457da55210dc96c8f048a7702fc684803300c600dc9398f2d0d5e017c78d853509d749b40f943c38a6a2c3205fc03703ba3b64045c8df1e21018e01b828f00c63bb403a8eaf05420a5468488b31d8901d63698ade80c70a3c01b805305460a7c14c8d091d5e3b144a686d324fa065c12d405592263ca201bced901163c847068f1b006e342429a80631e0a01d477680bf0a763abc02a83c309d63cb476286af05363df229dc08b1e423b640318f0500ea3bb405f8f1b006e342429a8e0d0d660a8429d8f7d1d8914ee0458f21006e34241508ed900c63c1403a8eed1e3614d494482af03c22c34158c5371e2102fe36d8ec51e52020415788f080eb018c782808b1e423c6c01b8d090a6a3b6470682a300ea3abc4db880b1d8a0f64794833f0c0501d60458f211e3600dc68482a300c63c1429a8ed91c1a13ac76286db0b2249ac4778e71251e3cb400687b91e5d018e7068f1b006e34240458f210a6a00c476c86d900c63bb41518c330afa1fdc46a8eaf0e7a1ab40069415054e3b1447383270e763ca2031c08b1e421b647068f1b006e342429a80311db24aa4757805507863cb435785d311aa3e1c14d8e6b1d8a01f441240379e3600dc75780631e0a022c79086d90b1a1acc76c8e0d00ea02fc77682b1114223bc37f8295133d0ac60458f210db201242108e6b230a089e2a28f10817f0a7c2be4075851e0b1c2be8eec80c73c6c01b8eaf0b1a3b640458f211c1a018c14782b1058e3b143048eec80c73c6c01b8eaf1c1a022c7908ed90092163429d80631dda0a7c2be86d51131018e03a80b50292365c0a18ddb017e02dc359803d044e4614735815d00c61e4c14a8843a30e3b123c9c9cb086e1f8496c88eb03e63b122c6c08b1e4214a428fcf051e22213479440379e363b640458f21006e14a4155cf0513563c4201bcf1b1db200dc78289ab0a760aaa01bc0371e210aae76c857100921b4c15e825b010a49f428f86530b1a1df4b1b403781163c8436c86d31db20af40428d97009238342a2814f13660aac05a8ddb1d8a01c411480371cd508e6095820d2c45022e76c86c5011608e468444ef8d8a08e62a388cf1e51022e0458e0d006213bc14782c9057e3bb4757839f1e2202266ed805b24ea365c04487f9234a08e411e82ed001a4fe479444ef8d8a13bc788478b8d8a13be2a189cc897b1ba4162cea31e21022e70682c5001e01bc03d80791a123c147628031135e3abc76c82bf22e6567c78d87930a56022c8fa8688858b3c6c3c58eaf23663c144218ec500aa38341628d09006214ac76c82bf22e6567c04587fd23263c440a385430b5649f433284ee8117017c9f1808b1dda04b425e42c5858a151c36289cda60a3ca23c5ce0d139a3b143c58ed8939b273478291f91e21273676c89a31a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409c29090052026173c67a415d8f5a3d3a01ec0c9051e068c1168015045638fc7a9814b04da559c01e87ad0f4e40ec81e90270752174c35e874d0eca241c482881f234e099c8c28e8502ba05f2133c5210a8e4a0c802423d88e658b20f8c1a303e103266c18267047a068c1a080c884cf25c411e81a3130a008a123c499034624ec24f8bed13e108f611e8007126508f60d1823d132207c60f887be847b360c4e381a317da270424b8247047a07ac1a089bf05ba52f4440888310e620a41338643075d099e115823d03460d0474d8edb137e08c40fd81f91da605c41cc87bd0f720f544e14247834608bc115847508ee26fc1948990847b1ad44ea81a3045e08ac11e81151b06271c19a822112662fb419489c1137e0b7424b9246847b08f46c189c6847b08f44ea81a30d3a08b435384ad0442126419a893312b203ec5f682f5276e4ed44e089c50f3627443c6945f1bc6334c7d7892702f2222211ec9d50346360c4e3822127de12b419a895912fe08f40eb862f040908f610b821308c6075c1014239891250d20d1cd830345083e4c8899b046a264a0d1c0230346083c24c823925c225748a68723270625e211cc1a3041e1ad43af91bd0d6a068c3af822f04620bbc861895c841f25c40d1c1a32b12008c116822f0462099c13d89f1143650a449188fb0e921be410789c706da09841238fe0844f087c87441a384721ad424c81a3137256c423b892721d21fd4259827b082a288c23f84170f61068e11c86b50932008c13482272b62249449388b10fea068c25b945b08ee26b20d1c02306ca56241178231043e0cd41e490c3047a0e9c0a481a284d3562401182672b620db4491820f11f6138211cc02325c25624133836d041e08e43d48684841f02a41074267845a08bc092947a848f0e9c861423f85ba52fa11ec22f04561ce211cc49104d1089e07f8714841f112caeb41a3845a08ac7f08f9d052635e20b3c41b12d9058644e88f90e8d039e25590c2817f08b411585d4817b091ca584091a5b22fd2046c7d7090a216a045c6590f9102261268dae80ab04a4093802b1a9257b2020c6af1f1100ce29c9272802f005c79080331df601042978f1a808301540208033002e154400640419db2005c79080410daa1b6c7628f29067e020430193bb22ed01060198efb0082005c79086b123a2010402a8d090112376c03d808b011a1a0c6cb408d9db2015468480171e4249e49568ce71d89022e0198efb0082005c7a28f208113005c790804100663bec358927700aa342402080171e4200cc77d805b10bd0216b15885680eb34ec10a40559db2005c79080331df601040068f11029e14fc78d88371e09010676c800d0066005c79080411d8a0a6c4cb8d088083005c79080411d5e0a8448e8d0880830a3c02088f11e51010614780171e42006400780731a120a8c77691e500820c0c02a4041a3ca095412c83b30d1a1a3c8cc828705d6130a006c00d1a12010414780171e423b641518eed05363b141508eaf1e5e3ca405f833f2616003c3e083f707f24794883404180ea3c440208d97002e3c840198efb001a342401a88eb22da506c2b18ed9029a169a020c0171e4200cc77d800d1a1200d4475916d2836158c477926b00823c149438f111bb6208c37a8ec500be039c046404180663bec0068d09006a005c7908061103623ac477916d24d6506c0468563025a010203ac0331df6005c79086b124621bfc78280171e421b6c421400d801a089c7624037808a08dc01581670c1d003601b8eaf1db20aac0198efb006e3abc00b8f2100ea3b642b8800d010a365c2b2888d23d60a3c02382991dda461473586db08423c6a042c0371d5e005c79080751db20a3c0198efb010a052478282c11e3501d601b8eaf00ea00342b88ed8810b547c0a48ed880eb00dc757804700663bec76c8f11057a26ac0a788df13663c1454d80b51bb601d48b685651b2e0c3cad0963b2362095203ac845022e239a01bc0370a3d018e34f8732806f005c7908ed9052a00cc77d803708c23c6a020c5a71e2100de76c80331df6010400b8f21052a020c6668f11029e2a6c01b868900c62114473832706de08f4a11406380821ac48b691a5283650c43f385590c8a16c419b88110c5900de02082951136228c8d2809d0fce3e144734017802e34240318ed9010a383401b81dd017a022a01bc0851c1a00dc7578091002e342403a8ec500663bec77682911e3602242a08f05083e0ffc7354089806e3abc03a8ec51dda0a440428e0d0122018c00b8d09046e4894735408580ea3b1401b8eaf012200cc77d80891dda0a443f64037806e1b8c7944037802e342401b8084817b005c01b8d088123005c68480331df6148478d852324c23c12031c01700c6342200bc20f00ea3b140198efb006a024400b884924d64f8a048c0911d5e00cc77d85210a4e3c143738084802f01d476280331df600d400b80bd112d005e00b8f0502c239ac03f919d1e2105860488eaf00ea3b1414b805f00663bec1ef8267064e3ca47c8800d0aca365c3558ed8802f01d476280331df600d400b88a3017b20049f1403f80ee08e200bc0751d8a0a5c43783db11ce0c9c46380911d5e1a2400b800d1f223ca200bc05f00663bec01a82290d6e108c8f680170ff24f8a00bc5591cd608ac0198efb09a633342d884e70c8a) (ReplayFast.packedGroup 6 0x1a347cf829d05df08dc2078d8d00750a7668e8061053a3eb47d3833b0b8a173c93e8dea853b0a741788f38813b0a4c69f400b8f5e0b0438087030dca1ba4371868d0016531404e82ef046e103c01d82f520ce0fa474342f58522242a177c24d0f521ebc16087010dca1ba4371868d05ea0bbc14882971a320f842f882f685df0bd469f806d05263d8419d85c505de31e217ac2f51a7a0a4c7ad42f585220a5c68a409d8d1a1c0c00594c5049a1ebc04e82c085e3018414e833b1e7a17142e78f3505df014c951409d8e021c0c37286e90dc63ed47ef8fd5066a17c411b82f505de39ea005c24d0f521ebc16087010dca1ba4371832b05e20d9c1ad800b1f6a3f7c7ea85f1013a0bde01d82f5881e07049dd8b5a813b106c1f18b4f1956070c73d400b8e021b8c37486e50f5e1ea4126832b05821c0c0058261189a106c82c90670be20bdc62c93b51659002e37186e90dca1ebc12682c10e061b5437c803b081e002c25481cf0396472c205802b05ea119419187170e8623dc877826f013a3e6c1489066813b01b404e92a684df41641488f8c813b228c04e942904dd0cae00b8ec11e2e3c9c774806d254e1d341f08d67113d0bc63d787a90e021b9437486f9065600ec20787d705e10cd67da8d25053a3cea195c49d05890bde03685f107d21a2474388a3046e0acc4008d3f112636c217ac0512b3d0bc60e09575134d093637486e30dce3f2412687af05821b8c373904d052e355a164c469226509363d487af05821c0438186e50dd21b9c16482f1049a103c01d826106560bd416682f703c6237a195c04506520cac97a8915042212ac1b68c4d18b655d410f8b9086573b7c1ef8e628653050ca7b42f587a637b424383d108d208440a19488849b1ea43d787010e0608dc03882f507a637b43558303049a121c05a83d1028611a49218dae85eb01c43818701046e1ea43d786e50dce0b3417a91c5029e0bde2b5904885eb0bd41488f771eea384c0718f6485eb413c8288e411eae023481f42f185821b9c37486e50e061ebc3d482c90e023ecc7e58fcd05e208dc0388e2501c63ef48e2814f1f890bc637386e50dd23f347d98e79081e0bbe1f1803a85931ea43d787010e061b9437486e71fca3e8c808829107c23d0c01d82cd1bda103c1c18487046e0f42160c7030e020b045f186b517e60b2410f822116e62a6c17792e127062fbc9a242ef8d2e1a343d48dad13150b2638187010d6a2fcc1608be30df20bbc3d482c92c4e1c5c321898b16e50bbe3718f2a85831c0c38086b50dd21b8c37c87d705de0b045eb42efa17e16ac1b082eb824a0d3a164c91b2b610b1e453890e857717c497b92a680771c0415d803b19190aee38086e30dd20aec4968c430df20b02162d13f0fa10b0689f942885771c0460d870317be1ba434b868d0fae0aec32c8733192e50f4b2e87231f2a1eb47ee42bb8fae12143e287ad2abd02361d494e0800f001c0464055800e015201bc007006d09f6003827c8567001c74642b1800e3c7204dc00701350abe0038e048557001c71d42a9800e3da2153c0071ddd0a6e0038a3e850f001c334427b800e185a136c0070ce509a60038dfe84cf001c3da4263800e37ba123c0071bd108ee0038da48463001c6c8422f800e356a116c0071a9108ae0038262841f001c3cb41f1800e34da0d5c00711a5068e0038ce48343001c0d5417d800e294a0b3c0071441052e0038a1e8193001c50940bf800e283a01ec00713b900ae00389d2804f001c3b74023800e1aa200ec007005500561848258800f001c01387af0029001e35a81a30192360c003822d045647a40f8875e802b008c003822d0462007420580151b06059a00ec007002a12942548166802b068c11680c9045623d401387a90046001c1478015003a02fc7f48f3f1f3e3fc405b85470a821c942908fe3047650c40369299254d008e0d1822d019208ac47a87a3004d001e0be80230916001a011c0230346032401e828f148d001e0be8463000e12b40d1822d019208ac01e88f5004e08c40a5417d8046009c00381a3045a0324115803d11ea0a3c1188a470f52107420d83cf04f627fa003cd8302fa001c0d1822d019208ac01e88f5004e0a3c34e869514061ea4a0280c9034608b411580bf1a460e844b3417d82fa068c11680c9045600f447a80270462252a0bec48b08c6068c6c18007045a0324115803d11ea009c1478695045e08c43d1840b101a286c05f80ab260a0d347cf826113e1052e51d880c800f360c003893a807b110c6c180270f5e00f450180270f56052c06481a3045a08ac698826703b605f41d487a5086e3cc47368f5107d2286a0bec0c9034608b41158f4f1f5a0a54814414b804e03240d1822d045607740a5403d804e03240d1822d045600f40a5c7af1a610516101820508c618bc10a403d83ba4e040d18341000e076c2568415004e0324147869d045a007411586b50f5e1e948f48247028a008c9d980ab17da463c3b389b5041e219a013c0c9034608b4115802704d2559a013c0c903460054013814b04da00f43d6817d273e0682134c26d03ba00f2133c0c9034608b41158e111c420a5471b41678192059c4b8423b8192068c116822b1e863e8c1488fe482fb0f141c8841501920a3c0d1822d003a08ac7a98fb10296559c11d903b0d7a4b942a38541207a)) (q (ReplayFast.packedGroup 6 0xe8c4b94337a5c2454c066938102e2124432e93730d361f5c38b929721a625a44b7895f0756256a05dc59307c60e8c9c091530176159429d824d0fae112404a931d0ba102ee1d184910cba164c1f19153222a0cdc4a2893d0c364dcc9bb8dc30fae11244a184570942128c18a85d10176180c7e343378cba44548a993810b260f8c26984d525c24e0c12683c3012a071c0f3844b089227248318337140a278c30d82351456144c7b245d1a68a134c26a9153293641da2d3c1c722a6040e07881030039167613d91528b271714af983a3066d163627985a10c7216222c3c91f113a58048ea457d89a6135c320856913ae19b22bbc615130d15ae22183d2878b112c86d40fd9ad603f432d83c48acb252430a89448a7728f430a8a34828b14ec0a245618cc616e432b82131d164b240a5454185ba4ec20a2c1c327664ed40a2846908c6048c10393d904f5130633183ff04261304745453b831a06041ff93b48a4f0ffc109451f88e6126452c84b689eb16e49e844ef8d6a105c4c69109144913ae331817b094a13868a9938109870acc10a44c181d2052a0c3c5c1039a061c55f43f38b721ddc1f98eb8897b1294703447fa85222bc2ce446187462692216c4bb2722119423180f501d210b20e2c1bb038a09ea216d3dd07fe08ac108442387fe25fa1e2d5eb0302082423183ff04223a2c0df83c504550ffe09183fe883f4edc1f383ff823e00721f2c4ab034608421f1c3e528760f8a1fcc7d702610f8e35a83e3074629121f1c3a3066e18fc1f143e58d6a26344aa83e50c7e19044c0897b0eee57cc28d897312be12649c1892b0442343a1fbc3e70952195c1088217039618dc13d826f07910f9e09193ae87cb1ad44c683e389aa135c455859487bb55542528483268a10b494887df06de11bc0b281a2879300f443843c58c6e09ba1e1c4910cba1584105805322321414365898a878308b4a1743bf8192007427d85e287671f54989439d89b2135c1ce43afa4ae18343ca8822875302ac0e192570f4a079a1d3c78d1c610e8e24c87d1115e0d021ced1d328510d0626a84d70b290cee3ec867a84fb0d6c13e433792e628d49a189a4866b136426a878d0bfd02b60569424865705c40f4430d8cc64b8a181c117092e08841f291950cda114c9aa88d685ef068c10c42f592c22caa178d59d0f065042177c49905ba11d426042cd8eee0f9c4c542c192c218946bd42bba8b645a42c0429d89ae136443a42938ca61ddc31c85e10b0e16ec393802284df09ec7bd80ca849b060413d423786ae3f6a0dbc661045a08520d9c475096505ae0e093b703be047c09180c881c705ac31d40b78922585205ac7232c41027623a962c80db10f4af981a48077254c8c2400d9f7e31fa005d0a10bf23a4a002c2c10dc61ebc00580b7000a416437486e31faa1ebc371826f052e1ebc3d4800d0e061b940368d6f19da038c1f08d47036600ea036c7a90f5e1c0438186e90dc60b346f6804706060c34194931707a200ec2348261083608441aa8c4d00e20d9c05a400d8dca1ba47eb905b21960a4414b83e11f1e08dc6b64005816e002c12687a90f5e0b0438086e50dd21b8c346800d052600147db906b00da4a9c44d916d036e3d7c68d809d208a012495185c5053906de036833b0b8a174493e9044800b00343d486e50dc6436416087af0f52002c05b800d0526093438086e50dd21b8c37386d50be20aec00283d31e7a0e7c63e8b3b03861842002c5f105261c0437481b7083200142e285d124fa3f020dbc7030dd21b5401d92e91f8206ce0db81b3014d0aee2f8806d05220f8419d92e90b8a3e6493e909285271b943748e451c56396c148829707c23874678823780760b346f681b3861a4c5a006c00b049a1ebc37286e90dc61b540068e431c52395c03685f10e9a0f84177400d816e002c12687a90f5e0b0438085d305260aec1488297046e0e8c00685e718f62d640f483d30e021c0c37486e31bda011c181830d06524c5c1e8803b08d209841aa8c56801b02dc00587a90f5e0b0438087030d1a00344d18dd500924a8c96986350e02085c2348463095212ac1e8803b04c230e2006c6e51a321aac0db927d19c6521c006910b03650aee12682930f5e1b9437182ba853b01b414e414982920b9406542bb80da174c14ec33b20cd0a4e3d782930dc61ba47da4293849a1b9437486e3046e3f7a05bc00b049a1ea43d786e50dd202dc7d78fad1f4e3e7c11b8e20816f002c12687a90f5e0b0438087030dca1ba437186d5052638f47f890252072174c14882971f0e3d4469a8e83059a37b40238071090e02dc1e88fa108d200ec263914704c2106c6264293849a002c3d487af052601b47178fe91fde174c19d4293801609343d487af05821b8c148829707c200ec149829d1e8e0b346f683832b950a7603692a7113e2254401874d20650a4e6998d2f19d608de2e983a30009002e12687a90f5e0b0438087030dca1ba436a800b053a01b41788293052e0f8401d840f046e34cc15d8d2e85df0efc953429385e2093414e806d00161ea43d782c10e020bbc6948fe91fde0a4c4258f3f113645b495a8d0b1fc50bbe00587af0e021c0c37286e905dd0bc614e800b0f5e0b043728ff10e021c0c37286e9052e0bbc69a429d80161b943748faf001609343d487af05821c0438186e50dd2) (q (ReplayFast.packedGroup 6 0x44ea02dc05b02e61aac24784bb0cb21cc475c96550b9a58b4321863f1791173623b8473174912ee344962682e7016c1828bbb0c8627d43368c2911b2123c414817319621cc428d8eb90ef232d4a848c7482e7016c5dd85cd0609016e2c986b709aa164c35b86c30cba12449c093950976083c255818122a6529ca2b83c30b5208446eb80c31d9a3bc40eb846f06ea33fc78492af051e016c0b98f0e8ba7083c2e946c38b2601d435b46bf8cba063c3bc84432caa4e7410546b78d5e0dc4a9046afa1c618222e6c6430cda235c46c8829113a190c0f580d70b0207dc9e191d50ab231d438b88792b3a173465a46aba37a33245c34593860a164c5aa9219237a2c8a354cef90e8d1a9eac6822c8d3f1164a5e40b58c8202d22c9cb69060a48642c9869d96aa332458046898c8619045e245938b2632e418292190d29164e344847f060a48642c98b610bfb1904b134593a43232c4320866d11ae45c48778a3926b21f442ac87cb2c42164c22d88790e3e1c643a785fc8d2f1cbc39480228d130c1490c83050d1232e434ac17f26ea322a344c3050d12197434a87312caa0c0c9ba8c3c8d2b2ccc5b0868b8c822582344c2c118a51a16110821b179901d625582df091a19ec03a83e5034608acaad821680eb06e40c0807487e30fc4490468388f607ea17cc48106c60be22e8d3bf0a4a1744614458b832a078a27bc4f70b1519ee246886481270d6404946738bbe17fa334c5a91b811916240835911b9185e30b80d901ae2e1a30bcc2d01aa2f12304c5a90e763c322fec78f112a17f205dc0bb0fb917fe05d868a8bfb02ec44745f98176238a2efc0bb0fd1175605d87e08ba74d6464945d1a1c632c22c9c7cb0dba16522c3d4f10e9607521f6c37907d9149609b88af285113be094817c860b1ad427784a115da161c53d859315b2087c2928a91156e4e549c091532aea12ac1078181255e0c122c9d43b14f5161e57684ef094229eca1d8ad9043e2a449ca8ac50b0e105c567820f06e1161ea1d8ad92cb22aa22bec1ad25e915de1c19494850b4dc4142807d25e913be35a84ee8acb1cec81a41b781be4e6a089c6511e4a081c02584a9036e03040894513a7020acc8a944ef95da12842778ab70a262b6410f8a9114f612ac9c093cf0922083c9ca818103460f9411582e5278a11bc8a288188a2713bc55b84a31c0d13be576851309de2b622b0c115276114ee08a927a89df128453d821f15224e5456284730a4a2aa49ca8ac5064e13bc39d8cd08a4b128453d821f15224d0c574863f272a2b149c08171093e438c57294290ab2161c48f892524e2218c45881150cce4edc2e784bf159d144e2898a910a4a25ac55445258a262a448a980cd0cba1a6c56284790c524b72289c1eb14f6129489a8ac508f613bc50c8aa889df0b746f293b106f204549db8ace89b31c5c85d44d78faa1492250c4a115da0cec56c84d7152224642558ab72baa11cc562939514f5135e2508aed067654a456c44a18942135c5548ad92c4e18fc3208ae928ca2b92200c401098705a426144d7894246f456c44a18942197426b863f2be62ba226bc6292c4113569c0818122a64f3c1f280f10455134e24b91948943128413b96270fae2b62261c07d03a91286250931315ca123c13b945b11ae43bca148ab705be45c4b13935925be2b64567811511e60d6444244a189422b64554944d152112862508485099e1c5c13b962089432aa45488ae5021e263a23fc2df0a3a0d5c7cb4461937a516a1d3c359087a48121cec4f727710cd608a93b48367123c75c40bb836602ec321833509b2135c9e4966a866b02ec0d9821d043e0cd449e943b12550cd605d81b3043e190c0f583a7066a0e744f9433589b2135c0d980bb279222e410f89731ed6139433881ad147a0cd450e43a7817606cc32181eb0fae50ec949839d12c90a26240828884031e543c8802283671ad44c680bb0d6a0804522847721d21ad40d989fb0176080452284d909aa086c4a784e51ed619c453181ad074e28920d9c6b508c2295c05d847f0c8e29741008a450eee146c4f58477093207aca148de505ba248c4938377276221743fa832f0366097c0bc84152882289223fc6b501760804522849903d6136426b8877124a1f42230c6b50402291405d84d709b207ac3248877124a56c2100c6b504010eae38787c683ff1cbc3e440bb8d6a02ec4dd91530d6a02ec0ff83ab14890f8e2528663098605ea1d5c6b501760806a1d898c83ff1ad405d898d0d6a02ec4dd83ab0402445450b83e3221228941bc84ef0302012c35a9109144a07fc0d681c32442298a0ffc1ff04250f8e35a80bb13760eac1009115142e11cc0c0804b0cc6298c24c81ff276e289420b95f687571ad405d938113750c36051950d013200720ffc6b509aa135c08a81a308fe27ea0cdc1ff03361584159817d00f60c321d1c22d04210a76331814b043102ee05d829d0c7e26c4af9846086831df4a5b429d868222b43f889230fa2116c14e43378346085a05dc3e30b2602ec19b84eb07450cde2bb898081770f8c2c980bb066e0eac25086150c7e4e54a1d8a11047a14ea250c4a1075708841d544a189422944b00857c89434e548718a0d13ca11e487483aba87614ea19bc593270206049e7915303864ed4060801d00f6523c99e85d0817702ec49583370747) (ReplayFast.packedGroup 6 0x1c043ca86f6852b3e9414a9016863b111416b42f5920249cc3e44139809201142f1403f84861ada016c02d05ea465c01f406d8f2201b2046d0151fee14c4696403f805a0bd4240803f221d02260f491190aa101b63ca87a10d2e1f0a01fc02d094a0bd424084cb005a5174252866306c60bd4044848109c21994218843d02f608540e6831d0a4257cc989834500da04e400b8753007e16a43ab8505255e3bc47008009011a3c3a18ec2f509c21d5214bcee119fe0a5c75d42f58fae00b2120c603245a18420fdc01d02e6032a09cc20102725352044c4eb005b00b498987ad005b00b40fd8665063a1d7a016c2f503f6292c3bc802c80f3198c0e182f6805b19942d480792bf207ec2708f0f07220bb433184ab2a62085caa8870f024e022401680090d7a090441e89030ec21d3421d42f583f6292c17a431d8e2607ea17ac1fb0ea201e427086650ebe1de4afc82f509fa1de422194ed0cae0b84aac93b3276a070c2348613249a1e541b9831c89fb19942d684fd0e863c3c77885cf0f610bd60fd86650ebe13843a880792bf20bd23eec7790f8d152e2a580490aa5195e8d184430cad1f1e1e8940b23b11d5633287548f7f125424b8aae8f5b13843b3c66529151b3e78a8ef322de3bfa27ec4fd0d9e1ffa309c7670c251d7eaac91db2b3a1f1c32a87cd0d2e1d7c0cf87950a2247342d4861108823cdc2a947138cc61df42dc92d30ca6599c462867d0e261efa3a8c1fb0ea2198caac85b92b3a1f1c34b851110751d463a88a4b03f50c7634b831c8ea301e4afc87dc8dbb20f448187610e9a4cb2309c75f0f65091e32c824683f701e427081fb04ee1f8455e8a89128219b446c88292c9e05c43e68ad68b2f15642cb41fb83f601e43a841fb89c21f8436e87e90c8611ec33688d91052593ca8487ad03f605c45a980cd0c251fa627080790fc22ee431f866d11ae43bc9dd87e7a6b22ea236ec7e109c201e45ce86430cda235c87793bb26b2319a1d5c6dd119107de32181eb01ae15640fb8db523a906861d581a08fcb19045d647e18fc211cc27090e88fc3138466487e08c27070c3e687310cb24c4c28d81ff0f3a1eac92b861103ca184ca7f47e18cc601e43ee863d0c8218fc5d08ba3091e0fca3eec4e12c4d1f1e2dc8655091e1ddc3e68eb90a36423a3e0c6430c7e2ee23dfc55d029613e68dd879509f11ed62d58f08875f070c33183ae8f63258462840e785be039a3d6c5812c9e05dc6574797819217923a8c79703861d423cbc5b90f2e1d4624787508f2f1ddc32a8ef48e8719943a147939512542455e41ff891e1dd40ff475f891e1c043d486970f91134e23b84d281e71d7c079801c8f17507453c476facde2b2a3a1c5ad1e110aae32e87950e860aaa3b3c63123511d7e3af801c887710ec33647658932127cb24474f81de1d3a382c7010e0a008a3a1c7910f3a1d0a17bc4ab05ed1d468dd87511d711c4e389872a89f316e4013820109f2599a3afc9cf12191d46397872904011d3e080814a8e871a5c4c5440987121022369c473133905ce077817286330e24861419b8a0e184203cc6d30336198c32e938122a64f3c077870f02960854109873b025617e403d80792ab21de48f096550e5e1ca418c80232c5e1e543d786f68e1f198c2558217042a07340d146d3a1c6138433280750e1e16a41b98ecc8caf007404d938689c3198c36986570956138410b4725893e49ea32bc65709d61b4a38ac0510645195e3a187150da61c94536874f092e438c29d8a768337123432b90e10336081a392c74f022a2ac49dd8ac90936438c392474f8cc6085c109846b0e9e4f3c0a5474f81de032c31990e08e871c541108b2b0da6438c2928b508e731e849cf4725a4f62b5238ac6d30e3a19ec9da87150f4a1c9238ac67b276a1c54392d51d291e060400e80c122a51c7633d93b503861844494925700f618c400e80c121c11c5633d93b527761c3c9b881c30cc619749c09153273e475c155818101de1e843d686f700f60072387c67b276a070c331844b2a3a079ca478181015e007406090e10c621834867860e8dcb50a423986d5882e3602369c6650da612ac9d9886d06b2381a369c6d324661b4c97781c30dca088410e8b8f0896079c057942915161b544928d3917711b9697781c30da6112c0f380af15161b54387821f15061b94547470f95622b5c372d4290dc3397c78046d58386198c97190cf24fd1b4e9dd86d325de2a649da81150daa088410e8ba90dd62e3a36ac6d325de4eec9da811515321b5454186eb150d1b5636992ef276a045454c93bb043e2b243758ab08da74eeca2e817b022a1b4c5388a690dd629b2369c115043a584457b86eb15e51b2e87b94288d13016ca1d86650d2a4c4c2e986cb0d12258459946cb86b25242361c7870f951ade37d92eb07a51aae1219125063e1ee4a6746958fae016a342c46f00c70eec40c898b0d22018a2fcc01b001e069a22bd39708ae262a2e9c05b2876016c1eed3cf0cba36743eb95f30d360f7442b816325e9016e35a805a8ba3123c89b45cda51e164e2fc88e88977130c1a5405b860a164c02d8cb909761a142e68c350ba213549df8c648ba34e1466045cda1c601d4660852518c912ee02d8cb90d2a0c120b9c1010039016e2c9830500b6088410e8bbb0ba2314c03a84d50ba630a465889230e46)))) (q (q (ReplayFast.packedGroup 6 0x4e049ca804d112e09323b8c1c303cd071622580a9038a079a012c025266d0f362198365091e090c1c1924d079a1dc40c18250915f217c0f448a38f4648aa450c473117a204c1c995ae80573dac2558125037206fc015489f9f52110c44dc0ab22152266054835f02a1225e04a9392912b17549ff485f8306064c00e47d99856037c5de46798c9e1f6433c45ff822a49c22efc49724f5069e35a81a68b671c8c23a92dc87f307ac87a85b11ae1069e2d981a707f229f22d9c1a71306113e5b18b250e4616cc53e80d9229a1d1c22c844f297116ce2d9934d034d16ce5928b3516c6139e3919446834f217c5ab889509ce0b7c2d9886d091a12ac99b93cf0cba4e0438b88412caa3ae40d345b3912a139c16f835b095604947b5834b00fa00ac0b490c28ad318bc27644e796c62cd4273852514f9139e44a8b6316ae2cd49708b030c9207ac24b8989091e156499b95b124e21c5c38f8719123e248c08c811b1d72227443a87f111f62d9c2d985b50b2a1d2436c85ff09ce177c06e8568912b2d5c5b193851649223e1bc83b0911b2ca43c68b3291132bdc3c68b008fe7129c138843502ce1fca442caef083a2bd243ec87d0836468243ecb09083a2cda43dcaf708362bba438d40b2c3d09ee13d820890d74eec59442ef882e0de4177485f8d6a2d8c42f84850fae04c453e886b23822cd2435c7d7026229f424284a525822f443398a271c0e2c945a18b15218e2d34391823504c23aa474c92b71d55219e06c872325b921961ad912a90bf1ad45ab885f14fa05fc9ba8b4290bf1ad45ab86b5237a2c9497095291605216e1af8fda902b105c57b43b98772205205ec48f0e5e02f218cc2df094e0c62425c5092509212606b8aee908b354c6888d428dcf2be45a98177167115562aa86e70a9920fe41f80d901ae2bc2421cb1b04c22c1241fca6701be29aa339c3691b8d1436285850d0ce520f675c87172c410c26ace87830e220f3c184918a907719543c195a4907350a462743f785ca00721e4c509191905f61f383f7023e05f41e4803d08ca03d413d822d260d0b8e1718d74906f04fc8a9415f8d5a057a417c11525bd1cfe1a5807d0e7e430a412c2e52ae1207e09284ed07ce3dac3178637039609bc133481b824a3dac1fb81cb10ad1fe61c184a921860b8424394d50ff11ffea2d88d711b243bc8b887fe90232a8c9ea8a88901b48fc0fa81a690170d54401cbef231120062428a268fff190422d46c386be1b0c5f047f988561de43bd940b02ce08b491a47eda652517a3f5c6670fd3235c46c90ef22e2116e2ac87cb0fa216542fb845b10e91f86af98c60840b12a410b82110c5e08123e1c78d0b951ec6092950f1ed51eb6a2f9429171908161f383f7039609ec8888151008a08123cad3cf0eab48fc9c04085810a13ac5a88755005a29dc58f822123791e1623a8473182113ae275808515fa1d540168a7727562c7a3b0c7d723c11d7e58f8a7727562bf2015c35b12a200ac2479145005102163aa8663010a12ac10b81150ec24eec38785590f0a4eac9e7875f15ed1e163af8a708ec34eec01695ab16351d7e24e92708eb729ac1108b1c8c1f1c8c3074757a7aa2c723aac66309da0212307c47525fe1164307475186c2381a2dfc5bf28011c4e24c94bc85a30b44ad240bb81761fda344c2351c3d02163898b2f0e2602140168a77277e2c7a042c713010a12940bd81152852248c42e823f0d122c7a389c713010a4eec0bd81152b562ca23a1d1fb27851c4e042817b0d6f0454392468986ce381a32bd61114d1184e57a821d14dd183e9ea80df2aed18261308da28c07127c87f458d8cca1822190c48106ce4b0a129c785033e094a171c46910fd0946015869706420c7c17189cf04a2008a22bc0bf0eb50bd602982f480db123c03641fb939e07ea1eed43b07b90f1e329858c8577087415d403b83b600ea178c48b05e10056366801486c70d8ca9643b7878e0eda026c04d08ad169e30a8e1a837b06f42d34041853201022f1c02d0d1108de16f8236862f0ad418b42d1894e0b4214dc4a705350cb623a832c8bb708848ca43138c7e0c4a2e5c61512e916b62558fba8abf086c4174533843e2822274c6430c822e4a273c4e909ce19ca062c6410c7e2d7a042c0850189130624b94bc818b0314260853319922bf2299c0c50bfa130626080858cc60212260c0c5043e2bcc10f93bb15ee125c3318afd24f650a408a8921124e085c10988690fea11a423184c109fb549475c44c1898213f457a847323dd13f626081ad092e1f742208aef096609849a044d988ea47ba260c415082e1f7457a40c58cc61364042c65d22a64f3c04284fd01d213040a580e30b8203144c5879d0c1d02168a984910cba14cc8f09137005a021226cd3bb0cc62d445958b4515f2190424d8559285249ec48f8923124a045444e93c90fe222c410b82130b5e1654333846908c611ac283860b0abe1e743d2873b0b5a195475c84d90bc116b65a987dd0b92172c0d28e548abf2d443208af9226e2d4c2e385cb23aa4c3c06680df0e2e2c74a1e8323034a4a7c72545338cc64d1432e9153279e031407184c08a231904a2242e98abe0ba227ec02d0e7619942d483712031097612e8051009a082a270c5330bb510ee3d2860e87fb24c4a964363a3920ff41fd8610852b0a5400443458a22) (q (ReplayFast.packedGroup 6 0x1e8400b859902f624a43ef92b08b331664645878d18d916667558f17046a13722c7c06516ad15de3bb8ef4895f127c2548115023e166433f878706ee10341168e091dd201441c98eaa874712a41d1445f867e3de2228c7f30045102e2d0947887e7198c1f94397a57a248a1bdd0ef10b24f5c43942d1886e19fc2cc8377205d019622f859d2662019461782d106f6308459284ab024a4ecc7b58c35037e06e41368899287216ca1bdc37b05a3117c0328c2f0cb2167499882d118420e5c2858c16872f105cb2b42d180ca302424b859d26621f4449387f50a1a105459293b703820454365825f28820e2420f809f03cd08a6092822882f310ac16840658b3a4cc425680250cb2019409284e51ed60dec0bc81bf037209b444c850b093212b45ee9602872b20749ae858e86fb02ac2d0815282f32d345b4945f0b66248c20b88fb02f22d0a1bdcf6b0956049425680250cb2167499893b709321f4449387f5096610541bd848b07064afc3ee877f05a10dee09293b71686107458a822986be09c442d8be105d60b9c8a44065895a00942ce865906fa4cc4257873b2cae142c0324179a9ae595206dc5190f65019624c84ad025a57845ee80a92ba6213c2568bdd051e0b7499894292762248c42e832f0452019406d8ba718da07ac0bc40db85ba4ec49988417176607ac08c8de506f60e4c1cb8451072a036c44a840a895f2c0c59a8b4d03d60b74ab7884f1102143420a84171686122cb2a87790e2e56bc11983cf06ee37921bec6a50b3a4cc41be93b709520f9c0e0811f095e10a442f8d730aed12beae988810a1a12bcae98881086e070438f8c3f003e1c645ec471fa76e04542a047198152079a286c4990965102e6bb8d17278e33ba1bec4ad004a19642ce933116062cd40f584a907ce4eec24b82dd0e762da46f2942927620ddc48f8923124e045408c88bd10ba1fd410b8211065e12cc31b81cb04be1054136840b0a320df424596550ef22f2a1bec8bd03d626245a1837d06f61144450839301b61c5c38d87210b1e143440e8f728d4b1674a9145df822a48722dbd56f110213022d7d2ab0afe2262168c7790706059c168459d892212b4a1a8024891b1cb4123445f895a158c01243cd8c5e086212ec4910cba4d4c12e427987ce0e0c21484a90aee0f3413c9440875f0ebc9da445588da10ce1c38a48884715649c743c58192078217ec863110613620e2c11f0152217c0ef416b815210cc0b54025804a32cc0d381c500564b8462f8bc708ee0bf464f95b1124e1fd48f78415082e106c6428bf70ef202a41b289a129da16dc0c183fe85fb00ac62f92e1178e11dc24b848f09524edc07d811505b650a436588172186249c12f8c8507121fd400f841f23de2fdc20a8365048907166178475093207146a284ed0ce233043178c9f0b66105c64281fbab3259520e2c499185e11d462f82dd01f6327cab788810966105c6429395178e07acad88923276221740bc832e81f715849db404da156123433d80fb0c66080c0c080fb07fe108c0df81fa804b069c012804d038a00ac17e43b18ab2114a17ec1c525c22ef432481eb18aa0bf41d8885d28dd0ec65f58c9504c2127c198832f022a11749da8cb90f1a0ec41fa8bdd035a084c986855908a632da17ec49f10a107165f58c2b0e4607146a28f6b0ce232e40dc81bf192a1e342ce849d177a1f643e98649123e11f441488bd03fa1a9417e817118ee08cc1e241c59856139c62a40c3846a3d32026c025034e01340158025034e01349708bbd0c9207ac1b280a918aa127c2ac8719192a112c2db81150246047c96f823b115a1fc465b88751246114c2d787d30f3232e2026cc2b0e46030c62a804d177a1f643248d450ce232e464a933b23f6517a0d8c171297607f2061cc2b0e46030c5de87d908fa4d1c42790ef10b208fc08a93b7276a3254a2f8cb8818730ac16e849f0e46454c06180cd08aa189c22f8854818730ac16e849f22a64e540668c7708f20714ae181b0804b069c061802488a716c48e9945e804b00940158025091e4b8424c84530bbe07ac324871f083621442ac95b124f64cdc48f81150e2e21d49da8eb9194a16c4651471fa5c2177c32481eb091e12642ac95b124f64cdc48f81150e2e21d49da8eb917fa16c45fd45df89322de420d88511765114e970871f0bbe12645cc885117660984b2b8453065e217449195b090a314ec9db471f89322de423b93328bbf11dcb2b45b3893257da012c499004a06dc99895dd096619c45ee856b89da18bc285d5252ca90f163bc856a836f4e040c0859d037e3daa088c7b910fd009608893310bbe00940db8bd9078a312a0dbc8b9036e2f541e2c41b2cad044624c915327024e549e78181019a107c5ee85b308e64cca061c1a7018600ac28540c3834e142c1af80a9089601346a284ab024a226495585a50e120f14ae382d9009645d4088855101860edc40e4719889602a451b450b8a160d940548499089614ec2dbc15101ee03ac2c9c22b03cd142e44b8851051e126401281eb0c9206dc4f385592b624cdc93d891f12461c7c38c811510ea1fc447d93b50b2a1d2461a85090a1648c42db85928bbf4edc08a85df10a34e1460441b790a206da45cd385184106de39181b69167060c0ef48978152112c9c081810b3a06fc0f345b3982e16cc61f404da2a6) (ReplayFast.packedGroup 6 0x16542d08509173d066e0e193b3276a118c08a84cf011643f43ce819a8def125c13c81fb09a61bdc57a8b3d25c22c64388c72322991bde269827903f64e0c57a427984f207ec38887190dee05bc27481c5113e089c5cb8b8d172a18543f646f78e321c845798b2f249e190437b84de8e431c64597821f0c8612642309445162e1fe4446471984620212388c27903f61c44118822704722e5c0e28b8d0f1a172c5ca8a4b014d1c460fd823904f2089c57946f79662185459946bfa7aa2c8a0e2c4a907064edc21481c1292a0f9c0e24633843e25da27bc5a102460ffc13684f686ff072c739427983f60dfc35f827909a64b845258779088608c444f94ed06064cdc38b965501d618bc3198725022a085c109846b019608aa113c477044d1afe97084d314961fe40428afd11122c04320933712ae1c5c30a959d15fd0dfe35f86f709a6122c1bf93950462029c3888b8516fe1f0c5c34711a852249c3fa892310ba125c16e933709b20cbc3918bc3175a2f141f085ca8e0f11d4ab246f78cb2142a35fc4d309161de437b86bf2a4a262a35fcafd270a2bc2269c21f27490c0e5e28bad0f862f0a075c0eb01ee08ac0f181e7012a217a0c5c77d0b7a062c96940a788862994a8d910b0152029a0b7d11526d203d4074816e846308c40c982310386027c0f041fb83f60c0c110821f09a62ab49ca8a8289a70c0c10f822103f612b42698a8526862b0c31f94291242248c49289270fde217445887f50d7e2a840168d5900b51afe24b84ad05ba4ec408a93b5276e0cbc26c805b15760f7c1f0911c8d5f1e34a2f88bb2239134e24b821f044212b49ca827709a600b40ef805b150e1e344ab914d0c2a1c5cace8a8e89a74e5410f822115020b749ca8443092e087c11084ad09a6016ca1493b11242248c49381150fde21743fa93b7065e136454383df07c244745479451261a58c22dbc41b0b6516be30c8a8a89a715849da430383f616dc2f1830309a62ab435f87f904ee1efc2d78aae89a70c0c2db81fb0d5e134c54290e30e0d134e32184d28e0f17f456046af8d7e175613b8960860716dc2f181fb0cca0c0c2ea8cc90d5e2e2a2eac6bf14961fe42748499051616bc5c645b783f617542db8a9f155a122c9ca87791506183c55986f7aa4a022a2dbc6f70b6e2a8237bd395274a16dc54045d583f60c0c2ea91bd17fd17569ca8cc9237a2dea2d7c78d2889157e32184990abd163e06c8d848a03517c5bf428b8c8611dc2ed41df890e110c254838305161deca6a81668203063c9b49463020203bc317822b042648bc0ef431da8be2b320fdc4ad0a020884977831d14da125c32e81fa8a031404593858f0bc6292c3fc8b2f1652516c46b8599a1de517a2c7d1bd162d1406280830314de292c3458a768a030c0c2db8a6a895f19648f04445a9f6136218ec22114dd012e928804b008a0542044cf6b024a02a49558899037209b42d2870901121eca185c445063a0b3c383830a877f02a40e081df0302063420f436d894a19c41b688dc872b194c1df436d88ce1ec2157c2af044a09b20fad255072906ee0dd81f483e73584aab85291aa1053e0298500807318d444840258072009452580ff0e62146c98987ab0eea12bc2c7814f04b60c7a0a7c025095e163c01c848f01fe1cc4432873b0a364c4c3d487d70eea1eac525836d17ba096c8308db120be41647ae9055029e34fc29a81f286db163c01c851b26261dd43d5848f01fe1cc44328a4b04b60c8c236846b06d9096e950825b0b27027c0f4458f8072146c39893130f5602a41b2810506860b842c944af8072123c01280ff0e62219439d93130fae3ae45258b57166a2d0c5b384992852249c3fa9435003e2c0c0d28b1502ee0d9471c40258072069c144802484634ed48d183fe82df08ac318862f042a084c234812307fe08c40b742479ef2091a227c5070ded0dfe1c193b703820f9c214811f10be077c054959486f708bc9c0436d886e5252195c121278908961c48185260d00e601c943b04490b4619581fc844b0b4401c822505c710f424287630ef20b8a168c039269a2c9401c84a51c0e00e4168844f26a20da45a18b0303d62c5459a921f16990bfe38b808a85a3200401c422580ca00e2067c603123d01963eb90d2807301942c780250cb20b4401c81250ce23dacb2a8c95037e06e438b85af26b209b45f5892306fa23ecabc8cac80730b440328c2b004a4e0c5de847d03d61964520836d025a315416e84af192a126c11288332caa1c5c1bd884f05f60bfc01c80cf1bca4ec41bf811b0ba912be168848b0b1e009432c8599102e1c44b2a42d18b1e00940328c77095e0b422cec0a922190b460328c771856163c0129383177a11f40f58c5505ba127c1688c9506f256f42ce42d1893e4edc0e084a9022a0b42352c603123e4d6233fc47d26dd0db6032836d185650ec592836d86da369c1b6848b00ca163c01286592caa1c5c39395b70b33205c9db867129190db62cc943b0b3201940128c7706da12be09284e51ed619c465c81ad037e06e464a878d04da0de424e87d3113224845ee914a86db01940129383177a07ac23c8c5505ba127c39d8ed506da02a422584af192a0de4430859d8cfe0cd465c44afa76e0704b2084ae8b33163c24284a5089e1964af987d7144e19cc703937309964a4c3e290c70e76))) (q (ReplayFast.packedGroup 6 0xd361c880270e3204a425586e30e364c04a16834d08da1c844a991bf26ce0f52390d559068a008a38dc665230e16acb0d96451e111b8e33286e28e330e4401384ab0cca085c3318745069e1b8ea64871882230e4401384ab09161964525965502221c9c396846d070e008c38d86e90dc60d3238dc391004e1de425586592caa292c24581110e5a1154094838503461b242368727070e008c8c6871a8d931b24a9a471b8cca0e4401392050ef24bf438d85ab1a4e214c770876f15a51c6e32c94c92ca91c662d58ecc8da3502c36846ed8dda38d2380c779091604443d9846d070e4ff43cd86f306a91bf638085dd0dd20d5237dcb010c862652299cd5315f614cc5a746ed9ff2408ca7090248d9f4cdc5a9469f91ae236447090ef117a1fd40fd86b70d3e56ba35bd45f16351a4630a861916b118a612495348bf7049c0948df104c6110412c443384b20444a678432839f33e41fb846d2815072e0e581ce898f043c3af883f1b150fde1fb8cf880e701cc0584427aa9a17a20e7c4272a5d072e138885b039e109c0e582e50bf600721a7d175098e0d3a184c48b06121f1a2fdc2492b461bea2e6d45f152d0f460ac857f02a102fe25592bf017e0f4225dc46d097515d6094812709560b642ba82d68b2709d48784575868e09246cc44c7869645148a186ed0ae90e0609284ab06b60b7c2438a2d01fe32fc014432185ca2432117c5b922f1061e255818729d2068cac6829c840708bc10143118d5e29c2187c6910d1a1e6a159d487033a0c3c1e942318e422d420e2c2b303cd05beaf98c04820357cc5ca40fb82e227da05dc6430c7e2e5204ad1bd1809009e04a8027017603ec080943b046207140b78b8f1882314c32187ed0462314c22186190c2a313444d8c5084cb164c11540fb804e025405d80fb020350ec61b40fba87603ec5588c4f0c82110c132802d03be040402d8c410eca2e3c3c6821d288909965588c03272a4eac5c740fba87646c45588b8f14964eac60140bb804e02545938da71655009e013943b004e02ec188873b01f612042528367098e0c842238285166e53ac58340fb894a03ec08a82170c5e18a4a2340fba852248c42e823f1631009e18880bb012a1b3c07d8c0d009a1adc05d809506221b3c07d8c0d009a2e743219429124a22c449187f101fe1cec395869304ca31d430a861918e631bc1e380ab0b4213cc2aa802684cb198c0e193b509f20454639859b1e02141c63795c501561684382855281f750a449188fb10ba127c50082dd0bf608fc5ce80fb065e04540f5864308fa319c9da8de50d4609941c08c75229a1d24349871b0d5a18642e646cf8176025459c46b798e22e74320862b18ea09e6a148559123e248c9e486930fe209e2315c6b7276917ee0a280fd18ea31c432086930c2a4d0c6394311817617ec18880950c55117622e81e68bf70c442fd8095017650eca1486cf124a2e744588643043a19b2367d0e30a4a31c22fdc311017602542fd862ba8762af21c7c759071d17ee188943b017602549df8c0c8b9348fc2fc954a8623025405d8b3907ba184c188457d8d9e3a921e0c3c108bb550c97a4311858229ba0cbd1db032e121c21f8311007d0f6e46c85a686832d3c37e8748823317ec2ca40eb893648741988261179d02ee04a87190682369c05d40dd8662117408a857d07e902ee11881c502de18ac44f96190f0a02eca14891f124624943f888b10cce1854648878d07b502ee0b781c5046218ac44f878503d61fbcb0c873b0ef2127c2218a39196232d4a1486931d6e49ec2ac89250c36046408d887701d632ac2e485b5015635dc6e4889301ba02ea315c7790c551fbeb0c849f0fb250a449288b10cce18546578711184d1f6624f8cb10e2230a23dfc49f17021c445db47b18c2a1a4a3c2cba917761f0c5dc43db8c86172c657855907b6255a1a0c71928760d023c1c61527590d0638c80950f0a00b402d81df0682190c3c18ac928521e3449288b108861cec33385cb0c322b5c5698a652216573c2a2879986e640623c2c341093e1e0c5518711229a2b5438b8a0a8f070874160477b916222a4876866686231e0cace83112a310d06a1d939515121dec01681df17762ea4a2f89230fe20d0409b8bb68683077c5d4945f12461fc43c681170b963e2c5dc834117691dee9df8b808e43139c58e47198e3202546d38af90cba258cb2a44eb8c2a2bfa1f1c4eb0cb636741f182088e3302543bc8da72852249445889230fe2247c32186670c5602145a88b550def15641ed462b8916258c04543dba79209e62f7859483f7517c5a2409584f202540fd849907b6089c5c580fd009a30ec3888bfe87b7025413c8b2683372e9430c8b9e812b07ec37b82790336134c1ed9429124a249c45887f50e3219043338721009a4e048a993cf0c5603a412684d904560254a814721a852249445886410cce125c5d293370e22185438b8b7d03662e8a38cd429124e1fd449188fb10ba125c5d08c83009a1d243c28c1109660b7411f9343065e046c640829925f6172a315cb7d182a4d0c30a8c12899f185488f43db828a4ed435b8ba0833707ec37b80fd092e09e439d84d3285245344918925124e1c5c42e87f111621fd40cd8ba5099e0f6c5be851b0eee2e8c31f8d5887b7125c23a82dd09b2379407d832f07b62e6a267c62b19aa) (q (ReplayFast.packedGroup 6 0x1a720bcd337169d04461c8802700521df4084801502220d7c0d58125095605e422b86fd0072177448482468073194c27996670c7200e20bcc77d0f6e1c04ace41118ca6044427d819f0bd218d427641559aa6211468888051abd025e32984fb033e254cac985e8802b025c220842b0722009c0148109035608e40ce81250efa12ac24591db2b3a1dfc393818b0f4a1ebc1a78455118a0fdc3b9846f002a008ca83828102e23dac20a8d4b299205542c2857f1b6e0a545864155a99205542bc853302f2186457d8643053905e637d8b54812f0e440138029012e0422088c12507060dfc99784dd0039025e255877d024a044424591db2b3a1dfc0c58455086611bc172801d012e52d416b91888223194c27d819f04a604440bc85e90b7629220d5c22f0399067621e8e5c82f313ec0cf92fd2b350426014959d2be61df41c8802709561994084837508820f5c0bc8bef0b52131c8c49487033a490491d83d308da56a20bcc02903aa00a4af9848b0efe19541c880272b3a1c9c0bc810906ea11043be83d7095607b40d5846d070e0e1401181a304ea1c0c10b82d50c6a0edc96941ab8722009c24580290efe1954ace872702f257cc1ba84410efa07b407b805b07ae1c5c0c583cf07ca08cc15f8e6f0d3e19bc33686190c86532457d4109805256743be8391004e0424a43819d03aa2fbcb159189041611041eb81ab05ce16b2105c73705e107560ce82cc8213199408485a9098d042601486552b3a476c245877d0722009c255877f0e4e05e407b81d5031611bc172820b229e1ebc46281a307ca00749b381091e6e01f48f4876914d1082e255848b08de0b943be844107ae35a41f2801d285e52d416b873483ab122c3bf86552b3a12ac1c284550252068c0ea84fb033e109a07bc65507e501060428b6116aa2c043078b22805300a41c8802701ee0d6c092830900820214255848b0ef255c4237820b0422262c261880a867346241aa420b86120e44013848b2ae2010401480f706c20d6cafc8199810a0a7434e40f7808219942d480f70bc60e4401383a700520d5c3a582ed00821de419c819913164fdc38b831500121b3c105863f0c2a386c2d8817111ae236418990ef051a1af40fd85d70dba1b1a19cd5f90cda235c47090ef0fea07ec25c85eb10f503de02080850cca16a41848339098e016c2458779102e262c38b86cf0c7e185407b8e1a867319942d4869b0fae043c3af883f1b810c2602080290722009c16f830906c20d7c3bc8593082a0ce44c583c322a61c5c0a694a50d9d0ce6afc866d11b2238441487f509722d443ab8af886130e44013802906720b9c16f804109560c241c8802700520ce416f84ab06ea10f43bc83cc853b19b407bc8d721de0a7435b40298722009c2c4804106a612ac16f8487197e0494516802901ee1d2c042834b0dde1cd4a6a94f109860f921a9c391004e162409283530d420104042856903960866255834b0dde122c23784c304321cd4317870d2ca915a61c880270b120d4c092848b102e07421a9c391004e0b9c2c48125008212ac1a9830988821de4a67824b0e6611b4b2a898b0c5e0c2410c43538b12164c0208779010a0e440138665095604941a7842b05ce15a4108898b07864e04a1787330d8215441a945698856049425585690d1a450c17592d7254a003c86482192a0e18bc9b396548ad30b9c39985692ca9164e3bc8391004e049425583cd88ce11b443f898b2b4a1b441e6458980821994ab642d784ea1c0c16b454f85be074214ec66d11ae43bc04e81fa8083010425741cb86be072a0e8c4ab2a1e08420e6c125095646e40e881cd053a1376136832086a30c3ca63846d070e545c1a8445788da119c059411188da119ca0540b3ac26531a020c391004e01043a5838308564cbc0f8842b0706122c8a787dd29cd02c636480b080830e4401384ab0222110424586592caa1cb402081251ed608e41af84550fb901061c8802702221964b2a872d0e4e1de42458441008207b40598703057e54ac01141ed857a18a41e783d30e1e0e14a1783e4816704440208391004e122c22084ab016608440938129067a0ce48788d98816704440208391004e1964b2a8779088202cc0c3882122a6232c34a8e6f03da15fc2a786911e1102ce0888391004e1964b2a872d0e4e1de4245844109561f742368387070a008c13a859303460d549fe87b280830e4401386592caa1cb439387790916110402087a30e061cd401194b5070e115c0f888711ad101063328391004e10e432c96550e5a292c3bc848b088212ac26e86290e1e1a542ba8211024e04a42fd8d9901660d1c2908041055a185424c8aff0afb0a2c53c40419cce3b8c78c8f1500823af22bad53b285e0e146b444dd8e5a122c22084ab0aea0b5c108845500fa07c43ee41118722009c33281111ed613b411c838109ca254c31791d9069a1eac3d7848b2caa4d9c1ea83850986352c73786872992137498a857c869b1de4b2a936707a504465258391004e12ac088876306e904461c88027095604443d587af0f4a146c32c9655069a084410a81290c6e198c0f886950dc655f4aae80b9008a012429085890a7e350437646e38956085433186650dc6100cb0d84dd1d9d0d3632c96550e5a1c9c24580170a360e4438c834d2aba02e449780490a423b5c76494e11bf1) (ReplayFast.packedGroup 6 0x445404d827704424ddc3e0409b8722009c02393490c7a4454276930d0f8218f4285404784ea026c02380bf0242021402d8391004e4bbc9278187044203b409e418784ea026c02380bf0242021402d8391004e4bbc9278a790b961e340768a7082434bbc9278391004e00a40c394e9003604a49d7805b07ca06b4090813d968a1f0c5a9412184420c4453c40db810a235c46c90ef22e256c45aa845b16a1026e023809b0722009c13a84ed0c5e036c40f850b15f22d4458e80df02231c8c0b0933a81b70e44023802709da18bc31a809b010a09d406d8b5516a22c745a281fb0ab21c8c3c6891f0b9622745a9856709c6437a06dc3910ad6009a04dc391004e049404d81cb070610ac8a740a181f21684050815281370e44023802704ea13947b5895309da18bcb2a812501b64d9c3bc91e1091618d411c811101360484abf91d88243254c1a683d50f5e0e14a9d8e6f0aa5026e1c8802709ca3dac09284ed0c5e595406d91e1008208e428586351d2e2d3c04d818b2a76054c2c290de8137254c951809a82230e44023802704ea13947b584ed0c5e595409280db23c208e428586350b4215e474b8b4f21be026e4a991d90135036e220835f0aea0f4204dc34d0f5e00ec0aa40478722011c01381491ed606fc221809b009e22ba053c3c9126d026e33280470722009c05384431ed606fc276862f0ce204943bc965517de462404d92ab2b4a4b5c164409b8ef2122c2218f6b037206fc33881250956169406d809b039e053408840db888602a40f381e906be571c384827305b2217c1e5812101b6067a023c04723624da488a862f08860e4401384ab027a085a0c9c77d073653d410c4183843a08845dc4111895604440c181e3037208ac0d18192822312ac088819d0456064e10b82e51ce9026e0c980a503d1011e1c8802708861de402395190736092410c4047872209d405f8027033212ac9d9805b008e026c54586190529026e24587790116066425593b30886082c1ba914f03a20e14093809b0339011e1c88275017e009c0cc8779091612ac9d9805b088619942d482950c322a2c14d837503a2049c094819d10be011a0e8c4ab06a2074422b87b28537110ca7a81d4852b1fb414a4297a602021c2a84295aa2a087c1108a8685030fc4a2f42758722009c21c82e2827b04f40ce40bf872202fc013426783d63792131d45b1859096661386151851094e38287b2848f16841ce4233815e079a117ccb10c2a32ba0f6c4990bb501de03b9586817f005433284ab017e4ecc3388f6b037e052422181ed06be0b5c8bb81e910be0cac7bf808883db005405f84431ed606fc0dc84ed0c5e19c425593b3024a122c3bc91e12caa56940e7846d0e021bf4a15833882933dac0df81b909da18dc33881250956027c054822b02920fda0cfc5510aa64a7c2bd8320833b049c09488ae817f12ac00a80bf23624da40c791150c5e085c09e95e483330e0c0e084292ad64edc093885f03c5060e0c1819303ae0f92088c8b307c9011e1e9804704b245cc18787b2817f0054245811107060704214956b102e15cc172827f10be02fa088c111002a19943bc819d033e07b4a7a82190b520054a7a810f00b6110c6c581d51e12186430a8199154907b633285a906ea3b320cfc779002a04440f694f5033e086625594fd261a0cda0cfc7790916022c38b819e841702bc38481e701b653220f6c48b0ef2022c0208015088612ac8a78375070a115409381290346217c1e9804703d10756057870922ba1ecc1878504833357e433688d711b243bc414945f03310736a2f8c8e833f044499b819e83571264145419f8f8258820cec4430cc6070c8d182f70326549c1e9419999362ebc30f8c9082f3204456a4111ab660052084c78d093a5112076c7791316122c253838308560f3c95f86cd053610ac1c1877909161144a6340b1810a2d8435f8b00809f0b94090855d01da032a020c68d0d1e123201cc6650f6900a632d882104cd00563328391004e12ac014877d002a1d2c084808500720d5c1ad804102520cf42d4804f0bc63c4c78485870f4a39942fa8016809f02c40279487119605ca027c04f052e362c587884914d1010600a8391004e00a416f80410efa12ac10b86350c5e0ed2020c391004e00a400a810900721df415980150722009c014810900720d6c2f18357010a1d2c2558665012e084433685a912a61d149d088d70216445c877953f09860a5c2e64039810a00e40928a2d0e960b7c10c4039810a1d2c24382df0efa12ac01c8127025201041de831b009e4d6c131404fa422067c4a9804f042a18d43c040418252049c020935b1be1010624382df2c4a4f9c02040398e9600e4220854e807302143a5877d0071042652580148083121c16f84ab0072049c0948d9880730b7c255821103a212ec9264015802a00a4084924f012e0e44013819d008200e4215829c807304241c8802700720d7c014924f002a067404b8199070620ea04bc6430c822bf201cc0150722009c0848029024a1df4255959d0caa1c345f7873323121b3435082eb299e1104952959327a5005608880150f5e12ba00ac391004e12ac014877d021206ac00a8111085600e4092809706be08e40ce85c52b3a1c5c9fb81791d4a3dac78a8f190d7a00ec74b86811a023bfc90582a10a5a45620bcc1790c32))))) (q (q (q (ReplayFast.packedGroup 6 0x61e053811b970a026c8de829c817f029c04d80471a8a05247b581250ce206b405f864302360d840c38151019a19b48b48682830f31ac0848c868237190c33688d721de17ac075d359192102fe5d18baf17920de43c6922107ea105c20c825f17722ddc1b0830a814f026c31f80a7004e02fca84847b104e20a4877888311b203ac13985a7004e18fc0e88499023612d40e08415083a19ac30d818681d7026c05380bf2876009ca8488291106209c877847b0c7e062c07581d1a766124c0e193b5096a105499687871252079c0cfc09f07fd062e0139509105223642d3888308f618fc335861b01d6126425a811b082a10740e081878b3a079c0558bf082371b4c62484c1183d02fea1d80a70c7e026c05f811b177604f68de8b86817f029c013863f013617b42d388d721de1eb40c393b6814f18fc04d80bf014e25040c540a7817e3dac0dc81bf035a351433881250c7e026c02380a704b2067c09e81bb135254220ddc04708c2305209ec4990279067e31f8499027a320c64e8177127104f623b863f0c2a455a053c63f04da0df44a380a6817f011c0cf86710c7e026c05f866c8137026c09e81d1043a087c10c409b827a09d404d95f92876092410f821d008e2a8c55e81bb15a909d609e82c304ea0b36a1d82c995120a565c093bf171d09d604d813d021e19946a28275060a1a5430b866884eb026cafc813d05863514255820b287609d42d8810f15122e0406c85590b96199c14a878d0f12235c9db81c122e221e408a94f30b2e0eac66342c3827a0884540809b05434e145464275a8762eda09ec09b008e04f413a821f05420acca2e8cbd1862067c2738c60856732bc65a93b51a8a04543928c50854309d410f813d013657e4150943b03d6011c6398c2701be0acc30c8ca901560b0c628872510c204549db8c90858711ec7b58671035a32441bc945f2442247c20a882905a10ace349866718a2235c33890ef2c110a86a1d8cae84eb04f413a829da8762ee213ac09b04ea2f0a14dc4170b6509d69c28b84827b026cafc813d043e09cea1d825883171294023818b004d096612c827504e64edc9dd811519621c946294273808e09cc0f5829b053a30a43158c02853b1d948e190f48537323c61286a5189d09d6023827303d635146588c2901be43d42ac8827105a20a443c88a511b247542e3866684e7009c6a28c7484b309cc02382590c2a1a4c62783f9180509ce02382591ed619c40d686af191e0fe460c4259804e19c43e18c66837743d4414921a827b50ec09e419f894a062e0a48f6b024a0d840df81b902a20b0c6aa413d808e026c0cf95f90376062c04d95f9037604f20e7cb830c562e1a0ddc09b1a8a19c40dd8bbb178a4e145c341bb8c2a57e433388d711b243bc8b8845b0605067e0138d450ce22e943e18b9a8137011c04d86430c7e2e140cf81cf04ed067e321863f1746067ca1d87c0833f18fc3218625093206ec5d7819f179217fc9da41bb8c4a17fc9db419f8c4e0de420b8861244202ec0d68f6a8137067c10f821d013606ec10c8249843e08740f580470c2a0c149dd945d1a8a2b245518abd0d4a2ac2123cacd019e0c7211fc7c3157508e69dd805a8377067c10f821d013606ec10cd43b15ad06ee04d819f2876087c10e81eb008e2a8c55e847d0376016c9dd8d451592361c55841bb8cb24ca4a2f94292a2a2ac49db81c1095206ea105c61526ee016a0cfc09b033e074654781cfa876060a0cfd43b0136067c02d8d4502374eec08d419f8136067a0e5ca8504422e720ddc5cb0f0e066a0cfc6150cce0a5446b9109276e070425490ef0c5e172c3c3819b033b56c4a148b8e833710dc070c38b271a103c20680e104fe11947bc80230eea542a0c9c1c10b3a079ca4a809f0712107a04dd43b0135057e0cd95d081db32d44308c908137026c0af821f01d703ac9db93bb07ce0454076849f0fa2248c492885d116208fc12c866681db04542548c5118a618542e586670ef61e1c46b892522e21f4421b8f8b037645441ff80ab048d03ae013819301da4ed49d981c3022a124c3e8892310ba4ec416e8c1901d602a6054841281db064c0f59429123e248c492882910ba22c40cd84b1019a03b408a823f04b21a4a076c37d01d9066e61386031921064e23d81eb1882300c628876506f24d6448f89231052204c47d84b105e61d1a0afc09b004e057c0c5d3b72776061e0e08115030e2ee45c787b11775061ead88923124e21743fa859d093211cc259841d16da08fc5b5415f813604f6013811b170a2ee45d78b95285211d424c84172201046e08d8b81171e1a4c16e861527620cd45dd411b804e1264050828f2b62248c492892710ba23ec45887f508e612cc20b8b8d16fe4874a2382dd065e1d2408d8f0102bd028623984992b62249c3fa84b3083a105c5b7409b808e35147b581250ce2013c0d681bf037208ac13680a11132026c10f80a718e62f9c65a8c9106f2106491040a7814e235c076c6671e0258f2053d0ef116e4d640538c928137011c05f86670136066c5fc8d7d177102fe46b84db21de1f9a04dc6671e0218545df4047808e190c31f8641013602fc57e924f16bd02fe023863d0ec2026c05f924f008e190c31e850b15f102fe04d80bf008e03b411c869b024103b631f864315fd026e1c88027032602fc25580470c7a) (ReplayFast.packedGroup 6 0x2e1c27281cf0291027602b810102820de404a8479028a07ac04e81591bca05ae2e2811b0fc2314a0acc3d900ae1994272808919624d6406f87230e850276321821f013905160808095085a0514af9811b1775051602b81010282025420b8145088a05220a2c42d02890526216811b172d051627293851789050604a842d008e009c2728ba5190606ecaf9821f18e9046e33193b3038616e4306925704320ea432a8463028a18ea080c057012a10b40808327004e517c48f8923124e1fc43fa811b0282190c064943b184a1bdc3494141abe607445c0411b812a10b4080849b064e009c1bc945f123e558c0f584790536015ca1d87be8203050408d945f124e1fd404a85c502022dec0b780c9180504060a0811b012a0404a2f89270fea046c0648141123e227402b943b02b2313a080c4790b8a040414d8b8e8283046c1bc945f124221a448f88290f1a12741ec80950bda015c33284ab09da3dac09281b7029218dc0d681bf11160fbc1fa84150832097c04481e9047605c417280cb069603341af8be516e2190423d81fc8237517c49387f5124a22c448f889d093a0f642f68057008e199401381b70112046c5be8c0d1822087ca2d411b82360504638815981be4d2a0a0c21f2979046e5d093851739029e21b80a681133dac0df8149024a12ac1b0844911ba0db41a7815902a2119c0448f7f0281032610f86d280af011c04a811b0ca644249db83e7038205ac31b811f055e08940fa801d0192027c02b41458de2068208dc0950236009c07e95f30326051410c823f048e2ec42698c92848f0de43728c29177611e4133423f972e089c62942198b720eba0a2c09502361cec01380fd028a019c10c86250c862eac4259428843308641078c8c8433083c067c4d31755019e03386270c86074405f80cf1701019e0e880671846083e30c869280cf019c30c8bb503d62182033c2dd08f2335c0334145812a046c07e8145171a089c6204145812a046c01380fd028a190c5c781d188e60a6a0a2c0950236009c07e81d1028a2dec10f818a83a3313430c87ec83271ddc055840b09e616842aa872d0525051623c829a823713b47b5804f0c6a06fc0dc839481371dec4924095812a0514013811b2876026c239822121d1026e62893bf184d025604a8145004e046c04d8ab52852249c3fa891f117a127c5539153019a50ec56b873b06e21c1c26c8cd10726558a0a2c09b012a011c086c4d50219046e04a809b028a02dc9da85d3270205c48a9811b287616c430a863f0cca199c46c828d0bb21d744c595e3292e405208dc0950136046c0a2c0952bd6026c9c09153030203c4081822b028a174c9da806f00f61dc4308933d0e71051630a85b1270205c48a984d50c7e50ec1b8866711b20a342ec875d131615fc80a411b808e04362559381279e454c1078491021a0b9434240ed98a61f0c620409b81da051404d809501da051408d81b701fa50ec65787650e21051607680950326074407e814528761f620e8c1b7028a50ec62941938c7e185434980ed012a046c0db87c328763102076c095023606dc013814508e603b40c98c31053630720c9c1b7028a064c0e88c608327046c0db8027032606dc08d8499004e03f49c0915302e203340c387111935064e239829b188d03b604a81b7004e11cc08d814501da064c6038c1f04171b54a1441938c7e046c0db86150d261f0c60040ed812a03b40c981d1836e046c24c802701fa05149c0915302e203340c387111939064e0db80fd028a4e1462e418785ba11cc20b82fd09b212fc441875d117a544c4c5411b836e44241f384a9086e18bc1df949508ca0e2413d40ed8c2a18fc26f409ba876309a04ac18728ba046c07680950356082a04ac18728ba0254076809b154e46f456b4187823603b404d81d1030e4eac0c9418783a2009c0c3811b03d603b404a809b008e2ad42508aa715ae091c0e0842f276e06a60ba87530352078a0e8c187023603b404d81d10416190c02393ab0cda30c460988d711b211ec877882928be07e460e8171038210bc0f1420ba756309a0e8c4ab030e03b404a937715ad064e1608c04830f046c0d580ed012a026c8de8aa68237046c076c095013618fc07681931282009c255823f041608640e093b7030e1e1c2e581d0847f011ca2e8abd2756303210cc047043208fc9d58c14847f011c30a93ad0f86302a10cc23f0941082e023805b157a1e0c60641d18d2a1214729419381da025404d863f128212641458047237a2a82076c19301da0254166419381da126401384730c7e026c8ca40ed812a3514076815fa876016a076c63f1a8a026c04a84ab041619ac46b90ef01da44249db81c10c5e057ca1d81931701061e217818683272a242e58787086e066c2078bb7021e0cf42c741879afe103a0afc09b008e4dd404e8b7c81db18fc280809d26ee02fea2f8ba8812b02fc0768095085e029e2548192812b03b40c380bf014e026c04a8c510e3e309a04ac02708f607ac04a93b7022a07040af87bb083a16745e9415f898222044418859086e0cb2076c09b014e02fc0c3943b03d6009c07681d102be31420e8c027033e105c0e8419fa76611a40e193b50c8626540b8937b033e0782076c02703d6086462880ed184d08660f58219194230c41778c608433062c0e8d1bd1839062ea2f90e50da5)) (q (ReplayFast.packedGroup 6 0x149a0d9cca70c3232c20d8c04d043e190c3364157838607820a2c6550bca0bd42f040cf98a21c9465740c988e64caa026c00f0512003c02680c9001e00ac5c7813b028a1a2c0678bb6819306cc32081570362033c06484e883670514b1341b18056003a0abc13b001d05460a889ed02ad0516007804d036204b40a28bb7044620d43fd800f009a00ac5c785590c8204ec096873b28521c943498923124a04543f893b7276a16545d48bbb0be617bc28485f106f221dc5da83f5015609840008cc2828b003c0268159028a4cdc38b81b2828b003c015804d093204ec0a280a7036e14ec9da41b7847e1b945d841458c82003c026802b0276029c0a286670c2a07445d741b18ac6003c87181588243048400a41a18f1a0a020cfc08516a9067640f881a82bf11b41dc40198032057a014d24f0051064e24183e280db1e9403640c5818a069a0c8c7910b7d06160138c3e82db05b41c741798722009a0b5c21d03ed00fe243803e82bf0084137415982b2190c10f815f0293003c0158c4f285224944588667001e00ac6279429124623ec24780a7029205ac354822e82d7070c9da80a9022a1bac5f2415f843e00de007873101fe123c43293130a36190c3bb87ab0f3a029c0af803702d605bc333963f1e0258ca01bc1c3276a1dc4331948f0152078c08f803682df55bc46b416b98a2310462686e126b10566007813b02b22edc0158b93019350a423989270fea03240538bac82b3003c09d80cf819e18fc007848f0e623ae43e080a72b6243940b540cf801e1cc407f848f10ca4c4c28d8eb90f56056405380cf02bf02ac695837d03ce058c27b40cf8cce057ca1489270fea05ac30d8bb50282033a0b5cbb902822eba0afcb950c362e420acc00f0e6203fc2478865028b235c877819c828311cc064413b8056009a09cc3a1073e0c4a065c1c503d1025623c82350129032624a9652814311cc31f81ec812b10641d6408d804e54246284089a1ea539433f40578382448a007d43b012a003c02b805b0b72070c3318089008e199432a87770f9a16a42f08195030a207403c8009004e0dc480e901b08760e847f34089812a003c02b815f0ca6198c0e185b90c1a49fc27c855b2595019e20b8cfc801f02549a1943b001e015c33285a9021e0224033821d2756362c06b8cc91849019e0448643001e015c33285a9011a019c78480cb0cda070446c8e65105217d486a8178811b19942d4810f043e2b5455180df0e4604ea044c095001e015c33285a9021e02840a08221011a195404480c90382442431a843703ce04e40084089831602220a0cbb717021c8c06c813b9b76200c6de40a195020a84544400f812a0644007408d804e4dd4164400fa876003a021c21f2c19003e050804300ae003c04680cb8c86032c32193ab2c4e3062065d6271591003e02180570142087c10e8ac90952070400740a1a876028402180c9011b12a40e08057001f02543328437001e00441b88777011903265bf91bd17510286a1d8043012a015c33280a104422ea414a81c1086e003c00840a18cca2a245439109276e10dc99b8637001e1c5c4cc40678c860422021d43b012a1ddc04a805701920dc4050947502e2010c013847b013a190c033808d092627dc0658101a74e07e2065c1eb043a2a8c4308ab0814319942d590150b5e3b32046c5ed0cca536c10a82110c6a192cb33813b09e615e47198e7f202a17cc803406780ae010c0648371206e1cec0138095013a0f642f680470cca08ac080855d0c6a56fc0a2846308d6124c1068eb9019602842c285e702e2075c4fb814100ce023462641458aba085ca4f80c723e604ea080c665028a599c40e84f30b56406caf38fe68193025404e83d90bda04040648095013a12ac0218643037208ac0d18321042e033431a92d32cce05c42c28eb908e207f42cc8826828b07649694043812a015c044804328760744164414189e61ddcb3385bb0c6a18e4a3a81bf045607649dc80a10c960834063813b249211bc3de87050f6d028610b846308d63ae42bf890c808712ac9bb80a080230f940c281e2801f0044007819509f609a411d85ab00862a52050c0950eee02541ec85ed013a0284080c10107ca06142de92d2820312ac0dc942f03464b4c31a82168143025404e80a101930f940c281e08143025404e84ab00ae02241bc8047035a06e411581a30642085c31a9667103a13cc2bd80092442105c1d08bb50c3242ca04ec19509f6179a044c047093a453438b95f31d72072c5ce847121d1015e02b8095085a199404e80a70192050405081010292190c04484e702d5022621680a70202139404440a1812a0274064814100ae05140504141814e046c60f40a180ae032404a809d0282029c2168bb10b7208641d4877728e60282064c095014e027402b80c90c860564af989471831056602b809d0192190c2f68095014e19940a280890292139caf98c40829350ec647408988fa029c27686350c5e022464787770e46037c0d885e4828b029c24c821f028a11f4aea860f1889051604a84ed0c6a18bc3bb80fb0bc9032604a80a7085a2dfc0648100814f19c40534101abe62ea2064c095085a126406480a70e222eb2064c42d0ce24e145d6409d812a015c080809d019257cc08d8c28819305140a0821f082e03240cf88871162098a0a2c095085a) (q (ReplayFast.packedGroup 6 0x27e0bd89290fbe1452046c2dd08f608d417d884f10b21a8c5a5408986f210644154077811a2e3a032cb2b167243fc58e406380324e0c0158037004e014457a802b006e009c0288227269a2ce2028c0190702011a026c61911563e2a01ec0ff0e62123c432403780324e0c01b80190056014401e8037806e006432c83910bda00ac0328619009a018cb05404d88e6062c015804d024a332403b404d805633240264065803200ac0328af90c86512c3e788d711b2236c59590ef105223ec0fd964f2a1208a40b88b5316161ddca3a834080cb062c24c847300560194092863300ef2bdc8de827d15e1019624c804d0c86591a026d5d515e500de01b801900560134028c6150cb21f5caf993732526258c598404d806e00f62528391003200ac3eb95f300ca20044be84852526132c86381a5018a1054728849f285200f466c8f93181e247a01bc0510722006401580370cb217b4026861900c71ddc5a783c709e651d407c88090bc100de015806315f2190c1c880190cce255c34988d70f1a00dc8778b45024a09f436180eb235a594403b406380562be432180190b422d3c30c86930a12199c01b88d71ed645c445b81ad0231014600c802b095a087c24c95b11246249c3f887f5003e014403b86250c7e165457f850915f616840564051805656c449387f50032087c25685ed00a2137c026861928ca2bec056813e80a3087c00c802b0b4256c457d89250c324b3a025d383003100f658d888f1609006600c84a50ea200f401580190096005425280ed1c0d00f60138019011212f200cc0db013e00ac0258015010a0494276862f0c6e00648558f6b095612449c0819d0f2a018c028803c813f009c06d8105013e04ea06dc04b0236049401580db16a2067c57c945b08c2235c58e827d21de07ea08dc04b0056036c5a8868b1655036e01580972c4d01b60c58af68097012c03680db00560d9c02380ed906e4bd4af9879481b7012c0368361004e02260158085012e0d84af98089165e2d843d88b5e811300ac042836706c20da4af98089008e12143eb8801218e0a1406d408996662c045b280891645036e023802b034a1cec0628e5919ba3e747f083a50732379442140c596621f0c594406d809603141ad804700da00ac0428f6b0f2a01461af835b02fa3dac4a981ad04aa014459c8b19270a2cf2028c05101b608d4004814d22a5036e5898b0b03a22c22062c02700da012c08d809f80564b8407680c5010a454c9c093cf106e033407481710746048c04f816f0cce047c0a2406d8056021404b80db0056012c036835b09da3dac02386350c5e15da03bcaef043e2c2a025c4bd009600ac042807709da04947b5862f029208148558953008e1d520a4c02b018a021406dc04d01b6199a09fc047043e11cc442850c80ef012c03b813b804e00ac0bc808510ae454c9c093cf25c203340b880ed0276048c09f8145a70a2c8a09fc73b023e408209dc49109522104896934513161eac3ce880c82472cbc5a88b47030e2c7a08fc0850cca0ab430a847305362d2203bc02b010a013401b80c50d2501360548665055a185410f8afe8097047c27686370c5e18d47b58125095600ac042804d008e012c0be801909224e04031803d807a4afc03b91430e663ae2025c02b00964f7a08fd5f3023701b4082c49100564d5c27e80ed84622caa04fd385162d01b60158085006e127c04f80a90e2201b4075cb1d043e2bc2054cb55043e2c02036c48f005601b401b409f95fa087c5a8406d812e036c3338eb90e2e4cdc5a8815115f101465918b1d19d22c6a026c2df04fa1cfa01bcaf3043e2caa015c00f05120144015800f02760e4407f8365009a123c98987310cb2146c01b849903fe1eac12d89f7064605c4170826503c5014601580a900a202ac007835b06ca123c39d809f27664ed41fe81570ee211a4235813f068a01b40c889290d2e1c541ff409f801e00ac1b280a902760144053835b013e03b43b28521009a190c0a49429123e2484491892510d21fc447d88b10e92199c0a885590b2a2fa46498cb527921b641bc841904c216d447283ea813f003c1ad80a70eca123cacc8eb880a3003c247809f075e4ecc9da85c108d6124c09f814307fe055c02895990645027e007809f06b6013432180a701da1a4c0d9804d02a20acc30d8caa813f199400785a502760e44053811b091e1ddc04f8eb9028a0c1c18a95bf02a611bc08f8123041a0f12054c227009900ae007802b001e03ac09d839101fe0d0c98987310cb2146c170831f03fe1eac12d8105045602a20a8c1bb285103ae39d800f036e02ac07593b303864ed43b8846908c602a40918363068a01b40c8892904a103ae0d880a7001e04ec026864303de0584075866d0cce05640769429123e248c3f88829009a199439286f7022a32d4169815081db03b462840eb809a199446b88d921de45c4414883901d612c4066882f02a10586007848f036202ac026864303de3ae432a87770e2e06e4336815902c2199498793c309c603342f085e702a216f40ca83fe8377247c49187f10ded06e646b88d911b643bc8b8889d11f620e43a08559261e165437c8f6283630134007813b08f612640d8804d043e236447088290fea437425a8171082a34aa0dbc6650b4a48f204fc09f1d7219543bb89010bc2179c31a85bd285e) (ReplayFast.packedGroup 6 0x235c8778037007200ac058945f0da62d4c3e68b548163016400c803d0c8619ac47087f500562d143898b1a80db02c401c403780b200e403686430cd623843fa8019007a23340158059006e35345aa8713164502c601580b500b200dc2728b0080db00e401580b500da2bfc05895f315f102c601580b500b2006401e8095a37a2bc2036c039005602d402c863f021e233457c40118382162c0084039812a57cc0588095016a034c01c86430cd6235c47090ef0fea01b49d682bb01fe03b43698b1a81ff178ca2f9465168d01b653986d314e100e604a80b101a603fc036810500b602143bb95810071041605a8af7031603b2036c5e328ca02d4036812481ff02d453340d3816a003c03b80ff01a6190ca2588d711b243bc414945f28ca055c08240d380ee02d433788d711c243bc3fa80d3017d03fe03b80b504ee19ac46b88e121de1fd4a2f8a87159211ecab440b1812a57cc08380b501fe02c408d81ab01d9046e321866b11c21fd4535871314e502c608380b101fe02d408d84990cde23843fa94bd15e1046e05a80ec81ff041c04a80b528ca025c08d866b11b220a408f81ab01fd047e05a80970cd623843fa80d314e5046e05a8097021e2be2083c00f091e025432a87771d7210dc0ff87170e5219bc0b388db0f6623eca7740b1816a09dc0878a88812b02c405a8107023601dc08f809508e6205452c8d9e812b02c4083811b023e02d404a863f175e127451840958162041c08d8077023e178c32c866b11b2218c05a805915ee2be457884850fae4d3c3e28aef0eba025208dc11b093225dc050c18b016a2a1c0508bae8237016409c86430236512c46b88d921de20a4a2f868319222d24066813b001d04e605a866f11ae43bc09c945f15ed04e600780b521de25f405f411f8bc601dc05a86430cd62364414964f2a121e2c9d68b20820f041c4008238820f147c083410f893211cc8ab41078162041c087811b14f22d4c9d681191641043e0838801021d0466242805905be0d649938c88821f02d457c4107816a02c406d87c1001e146c989805905be17b4005c79d038205344f4917512ae322419f800a81b725f400740b1816a57e433588e10fea02c4069c49908e612da058c0b52bf219ac46c882901a602d403b85e30161034e05a95f90cd6236441488d721de517c06980db01ee2bdc53882bb168d03de24280590946003c1ac940681b7041407540d3816a57e433588d910520164069848501b657ec3eb843106b20d74863810f0ebe20fc3418da11b6604e457f40db80b2201c00740d3816a57e433588d91052235c8b890ef01d6054408d845b176d02d602c8119025a034c08380b50932036c00a80f7297a047c25b40f7abba02d2069c0db016a0054b13864126ea2cf205ac059023204b405a81070922036c00a80d309560f7459c8b45163a127423c813f0ba603dc5a9863f1d6d04fe00a8b39168a0de424e81fb0f1a247c49294451162189c31f8f6d10262d4c5a782db0eee13cc0a240d38232036c00a812d01a60f7459c40d39002016408c80db002a04b405a810704ba034c31f813e81a704b40838b1d0ac612445a983010efe1ddc75c872702ce05245858375046a00247a78f510afe15e43a68a4f1e82034c35d92d509e1052621a80550d4e4e3209fc491107a046433688db101e016406d84a7002a454c3ca80cd2ae6084205ac119025a03e42e980db016a04fc092c1fb024a2d4205ac0db092205245138b51016a2c720a4c119025a03e42e980db12d61ffc5a84145871a599a083c10708fe04ee39882b8824b397ca2d41198096046208fc4731631046608c848301b6031400a8059023e29ac49a8dd114d208d43eb8eb0823f046402c866506b2438cab6411981b629cc08c91bd14d5046606d8a73018a016423f8a770c8208f206dc059017701d4007405981b6016403b8b3301760524579864314aa21aa05dc02701b601640b08077801e00ac2f1405980b201dc03180db017629b408c897d027502eea1d807680b301dc24180630bda036c01383910cca1cec05d8f0d0b5216ac32d814521c6459c461852109e636742e28189162e097407883c10206525c77b8eab1a0a016479186b9046a145a05dc73b0cca047c631407782b2018c06d807715e629b40d58b2a80ef018c0ac80bb024a01da05dc0db09d202ecb138ab080ef056403b815282b3036c0138159023e05869ba8b2a82b3018c2c64119801e2c5c9d58af28177036c274811880ef036c05d80270cda2364414815700ed046609680db004e19b446c88290232055e24c812282a7036c01380631506046c55a40db8582036c0a981570baa50a449288b10cda009c01b849f0c4a190c58085ff02f5055e01580db0ba9054e16080db02a64bc40134153893e054c66d8af882a7127c01582771d6d054665782bb177105360e0891681b70b0406d4149a8ba064a06dc14901b60f720a4c1490096178c0a6414980c605220a6c00f14d646f45394149804e163408f92f114e50516252865b0906459c6ce88c30b91046e08d9508827f1f5c3b3413b804e2cbc15d8af2824b5194007412388e6176a08fd0e3001d046e41483da82332e3c23d920e820b2ea42c08c8e81ff2be42c08b5081f30214016800e81db003c58e93ad15f103ae3c98ad681b74d4400c40c5802a29ba056c41907d9)))) (q (q (ReplayFast.packedGroup 6 0x10dc08a81a3009a2a2c05281e680a350ec0028015043a00ac5588005002a00ac10e800f005a0c143219429123e0a340288ad528ca146c56b875d02ee133a028c005002a00ac10e800f005a0c143218278807b070421791090c5e11748b240398956084410a8127025218d43178796802b00f40968039002a50ec028865910024dcc57b87172b21014657e8095012e1fa433395f309d5005601c8015007900e601e812d000a0144977800f00ee01645c784ab01ce00e45db865914964c4c28d879d0ed61eac02b81e30422038440c4039807a04b400292ef001e00b402d848f0fd2199c30a861903063ae438b80392b222ea201cc437007101de32087c128ca2eda02cc03d288e1c5c096800525de003c016805b091e1a4c30a8eb903050146002812d22a64f3c02880590ba6067c01686630e1e03c43ad8b2b02960b742b0821280b30014028812d22a6033424893cf270201dc3ad8059165602145a880f101122d1424e878d229a172c38b8eb916a50226255822d07ca08440c4838910822d4c1a393350b950216320811080b30144248944700b21c5c31f898b0eee2d4a03bc5ed09224f3c9c0915321c62d443208059165612ac16f80e7108205cc0d183e5275e12ec036c3bb2ae901662f686650d26511c77c82ac80a300149c09153025a1994007917f0302438c01681730ba602ec39d85a900a204cc6b1901901320dca028c12d0cca16a439d9619019e1854333869311ae313c66a8422808f118c10a403d807a011c028934d1002018c00c802b15ee2bcc580849d285205ec491811510ba48744be8af080a3299cad9800f005a0c145419429124221a44008a870f1a0be401380ad14fd011e01e8a8900562be201ec04b07ba012c539804b001e45fc871802d15ae585c56a85d3006f18543f54015825a0f72005c05102f100160058cc90016001400a8077006e517c492892711621fd42d3945b289200140238015016a292c5e1819716e900de0058005008e00540ef80b5149617f45d6400b8016190c0028047002a01640ef80770126292c33688d711b243bc8b8845b0399002e0028047002a01640ef8077012602d45d48a4b093a1e342888bb6800b002c015800500b2018c2728b40801700dcaf9800a806f00dc0028085006e01b4321800b0cda235c01e88d880db01b401b408580da06ac59c406d8c860014b138abc807b45c48778077001e190c00294650356116c6384037801657cc00280b515ea02d40028b9d0016003ca3285fd1741002e0028037001601b401e943b167d01b6002861500ee178c06293ab163100f656181ab18e5002e00580370c8619ac46b917121de236400280c5275606ac58c8b390bc6517c59b811908b62cf2005c0370c8619ac02c800f05be002c1ac803d05f2322201ec00f00b20d6424088d721de01dca2f88d9113a20a4002913118d22aec0b58c6a801700dc321866b11ae43bc03b945f001e00b4002803d00da016400782df00ee190c989800b0a3501b6321866b00da12644bb406d91b2227441488d7000a02d40758c7302d631c201ecc6703562aea01bc037000a02d457a4037800a02d45d1863f006e036cb138b9c806f02d4002863f0cda235c877807711b245c422d8ba0802310dc008400580b200142518485006e00ac00c803d06c219643eb95f30ce657ec26487c5218e10543ae80b500da02248898b112bea2c22036caef22262bc201bc0050fae0164242934f006e01b4af980a10162178c8638801017e021432c87c50eba02d406993ab01132c6c58280891641034e0d28a6b14d21e2c34440bf8162178c18293ab164502c630a8a7905762d7c989861516424eac53c40a180b2001424287d7269e57cc0368037016a13ac04a913d0bc6095c577924515e1025607c8b0080db03dc002c005199202540504005814200ac00280b515f2190c23d8063016202fc03687cc817f00ac5aa40b18c8600ac05a86e703f2209c87793591689028600280b10932028405f805b01a603cc07d87cc81a702c400280a108e602d440a87ba817f028405a818b15ee06ac53840a1801e01dc664818b093202d40508a8728ca1f9409140b1800a00dc05f86430162034c2f180ec81a704245a240b1806e001405f847b0c86016400780d30caa1ddc073816d0161034e03b86150212324205fc0b515f202d400780770c2a02fc5dc892528ca22c4a2d8bb6800b001466480d2800b0014015805900c635345aa400581a6089c00240f3893200dc0798a4d14f2157c59040f38bc618542be4005800a034c076803701a60014079946516a20aec53940f38cca0ab401680ed94e64eac58e400581a600dc664800f086e01dc30c848f000a0164007843700ee186430a83190c86129c05a8ad702a232a432c93130a361e743368e8111b220a4b2781c102e2066c0f280a501e5034e05a805901a600ac0318af91a9a02d400c8059007a04f204ac059003200f401580b515f200ac05a809481a708e405a80d326ea2be2069c0370c32185405a800f086e4dd401c40058caa17443bb8eb903fe1ca40b391290f66001434b4039891e2ee401c8bb481631794036c171020100e63bb8eb90e5e1ca40b3912904a500de03686430cd623644149509006e00e401580b101a61274b2340d3abe62d22058c06d0c8619ac46c88292c9e05c4a8488e10fea) (q (ReplayFast.packedGroup 6 0x39a478b85211e4e338477b413382661bfa09bc04503ba22d2099c6b300de011436c88e923d63c5c2108e6903ae058c0d782a51d8101ce15a8072800b00140d3400d800a0032098c005127d0496002817e824700145ed4121800a3d9a08fc0051649046e0028ad08233001455c4111800a2cd2087c00515b504360028ae68213001430e4107800a1882082c0050c4504060028bb281ff001464c40fb800a325207cc00515d503de0028b6681e7001465b40ed800a32ea075c005197103860028b5681b7001465940d3800a32b2067c005158d03360028b428193001463b40c5800a2da205fc005169902ee0028b02816f00145ae40b5800a2aaa058c005185d02b60028c2a8153001458a40a5800a2faa050c0051711027e0028bbc813700145e04099800a2f1a04bc005174d02560028a92812700145bc408f800a2a72046c00514f902260028b98810b001462a4077800a2b82033c6490ab216542fb862c80cb001456d8ad1082e2b1a031c167029901660028c5504362e6202bc0051766086c64a403f800a0a0a00cc0050486546c17c805702fe077c096805900b6121c21f803f06ae1d940988779149653d4a6785a900321f440ea878d124623ec031921129b1018e21f812d00c6228c6b2403f800a00fc0984063ac5e0f4c47f8210807f015c0ef8059090e090c21f812d0ef200fc3558a4b24ca58bca679625197e084434b942f0e06518200cc0050032312a02cd3b3087e090c3bc962e80af04b401e4025800a0092028c0050d6a0092026c005006e002c2e9803d0cba3d545638aab000a12649c081810016174c32e8f5522a601340de81032c06105420e81e701322a72026c005270a2b9a025c00b0ba6197c32d8677276a070c9d98d4502ea118c0258f248057002c2e993b500564eca01bc00b0ba600dc32f86510cee00f49da81c3276635140ba84631e4a529c025c10300f64cf4a474037807a002c2e993b5000a4e040c091530016174c05b81030262523c3d2803680870014af7403d8016174c155800b0e3a174a01bc1c700f61842007c76b0f7251f4011400b801e110c0c7800b00ea46c49b484ab2b2e4452016c0050261003e00580750219002e35a800b001e4e540c2400fa72a0014005800f158e31b424d802d000a305c9df8ac6805b00148718c85022e49ea007c03d000a002c884800f0c5e1e1c88a8c77092e001456381170fa6248c42e87f1243a04dc9af8c168057118ca534019800a00aa007d1090c5e10dc9db81c109520534206954708ca48e4104400b8d6a0014005943b18aa454c0e88c4b03824edc01b923880171ad40078019000a454c9c08181279e12b40058371005a03c4081822b006e07449df8c20806f4edc21b9452805b1cec2d49018801700149c0818122a612b487181730e7616a40e88799001600ae2928c9e803350ec0028019277e30aa00cc00521c6149465940158a42023a007c005001e1ad455c400f8d6a001424f943b15b650a400781d112462b9c568885d21c64edc2ef8aaa801f0014a1481d112462b443f8882f276d002e21b90fa800f00140988ada800b0014003821f001e005400c802b1602139457994fb000a001c10f802b001e005400c8b0100162bd49dd814115ed00ae02580148033018c00ac00f000a001c11084ad25de00542e9801914da009e9e7870e803300140038221001e12b497780150ba603e40908a6f277629c420b802d088a1d6a00ac00f000a001c1108019002a29ba00cc00f000a001c11084ad25de493c090961714f200dc53b4015800e12b4002800f25de1244110801509fa29e200ac391000e12b4002800f25de005425585c50c2a1e541088115013656c200ac007000a003c0138473044229b40bc84ad25de454c24880cd002a1d6c14d82dd14e212a4a148541123e045445e82112b5a3be43ca4015800e12b4002800f25de124411090e314ee190434993370c2a1c5c75c8a78801f00140038221043e00640158015095609dc007802d060a56c40218925150a22c43bc844329da53c433381a30c2a085c9868a8e8087003c002802b000e006400a80e706ee088410f802d060a010c54780110eee2a1c0338038808700140038221003200ac13b800f005a0c1430a84de8033003c03a8015804e001400382210056003c0168305043e12b400a8277150650a4107892703a22a2c3fa8a870192070421b8233153100560158007000a088424c800f005a0c14332917f0cf6438cb0b873b0b521f448a98923124a03bc3f888b10456199c74786150be62b8c2ac8594800f0054021804d000a07bc00384e500c64d340544007802a010c026805100ae1294031802702f2006424286590ce61f5c40080071c0e4dcc3e284cb0d321c5c3d0809f16662c8c0468b1280af25f400c4051800a0054021804d00c605e400c864303de07ac59580a9093e50a439d93bb123e1a4c5a2806528ca1b9c0d2964b0b423932026c005043a07bc9778485094a01343eb87632be6465c9a78613218e034a026c005043a29b40bc81ef25de129424287d7100257cc2658a71034a1e2c2238657050a0cca021c00f009a010c013404d801e0144021c6450056001400a821d001e00b41828643009a010c9ac878d0f86247c491895715ae1fc437b946515a9013600281ef00560874007802d060a190c0e093b70632) (ReplayFast.packedGroup 6 0x55643b883cf291e007412080c1007a008c020824f0496016c03a4023804608041a28d8d0f660afca7b403d806e492417487290b5215c402d8da8806f00dc00f865d222a023201bc0ad021e007c026808c801b00dc00686b501a500de19d87d700f1003635a805100ee003410d80b7006e00f203cc051005a01da039c0bb019a05dc07b404f80f2140c061403d8d6a026a01dd2f3007900a601d81c3007600a432792588053024404a801f0052021c039803b009e1f8c1fd807d23061c3c6ae8852812b00ec1fd807d009e009c8c140918076021c01480730aa6181c02783fb00fa13b48c140738052021c039918702ad01ce05b864f24b200ea027c0290076021cac786f50de6055c331860b0c62198c33a80b6801b00949ba800c805300ec1fd82b50052198c0484029856a00ec18b81db0052076c01d85b9056a4a943468317080a021c2a58ea1029601cc02785048053139405c402180421224014962b0405023e012886c807745d404383fb04be06b420a803b011e154c91380ed034203fa047c3fb03b60ad46a583171a06435c012403b810e0fec2908157056a00ea03cc5070186148c2948ffa80cb04e4212401f80ca007c08d808d00f21204a2e82f911ba0c1404781390f1a517c13089230162217406e4079811a007c08d8065012a043c03c80cf2b62249c3fa814080f3043c23b80b5023212ac24382df197e110c3bc94f129da01e40d18305017a16dc04740bd85be121c1218357017a2924a5840b58886043c24a847703d650a449387f50966106c04782432a3603e43238a4b0ef20434b1793b307620c1200fc08d015a043c24c80650ff2033c04a8477086e032405a95b1124e1fd400f808f046e0356138824500a9032624c81192852248c88493b710ba18bc08a94bf066207fc39d927b05b6097c0868063a492018a05ac35719ee023a056d43b0119019603280c9015a04e4afd40ad8192046403280b5021e035443680ac81ab126421b81c10332033cb01841d276e023c093830d03cd03260328095016a11f416e8801021e57549d895ff10d9019603284a50fae121470384cb280604ec1b740658236043c24a80b501920194b0140c9823602d46d3810f093a4e14086848b0ef2566404540b1893e0e5c3e940ada37a043a052c0a5019211dc04b40a588e611ec04f4075825a01a402b8d45276a01641b593710c11016e096805a80db036c10d809880cf045c042405b814a03540584039845a102400e401388da560a003c01300b602b40738025000e043c01c8a4b08fe146ca3280c9013e4abc3d5879d01e605dc03384d1034a380c9dd82ac80cf146c3b5865903fe1cc424780e7038205349c6827f02be117c011403981b600e4036809f0c9207ac02d80ad091e0094087855900ce042c26881c101f612748a6871703863ae4075845301e501b601c805b015a123c07382df095601d432e90e1040e4f3c289874f01de1004116806d069500e606d801300724f3c1f2403980b602b4012810f013e035c033803909a2042e0928581019100e601c80c90ef2110ca7683e480cf07ac413883121de45c49ac87cb25be03ec033811503a603aa01cc4b101e61ddc01c401380b602b40738025000e043c0108013063205940b480fb02c2198c075878d01c200dc04f816301b616a408580d71b7e3dfc6de41638a361eac0f141618956016c05691ff01cd04f602d80ac81bf4424268403f807e107403440d9825a00da06ac0d5021a037c04a40d581b2035404c40c3a03e347c80440a581ae0364050409d810a0294130802506e61cec7d5405b81c20094087805b1a8a4efc042405b804a016c005809f03d60584064809d010a15044308115276e03ea04ec025021e016c005809f01aa11f404e813d22990276255802500b60584064810f0016027c06a80070e46036c32c809d0eee1e7407984b1104e43bc9ac80fb0382066c9db409d804a043c39180db0cb21c5c02d81610192002c04f80d505da1f242328467013a42e421b95fd22124edc05294410c6e0d240fa80c2813b12ac012805b0016027c07d8379093a517c3c682c5123e1be441484b101e602749ee83e5034606b491083f5082a097c3d98f7f06a90586012810f0016027c06a847d09161de40928161010a066402b95910e2e1c8c04580da82c31de4245886725ba0bfc06d4159819a1074054415783e6555c29a852b2131054e43e92531671054698a84ff220a022a0a3d35901f5051615886610ca209340c683ff1d15050e25294330cc213340a3867881431ad4050413f95ba079a09ec74708b252e209cc13702720d84ad9808c82770d84262802d0892023209cc025023204de3eb802c82671934a2c412382224efc08f40d187ba0a1c0124093a1c621b2034c0a50436024a024d2e725024be2022c54700924a8a00bcf17008a005c78f82cb065215247864017826e3ba40a1804501a23c0c0918ec1053204cc290852f29ee23fc77b82bd1cd249cc4118eab00d23c9c37883a125f6005a099c0d11e0604cc29f8f0c8267034478181231d8204dc7748143008a53dc47f82bd1cd23f4c75541238dea0c92068c1371dd2050c022811501a20a3c14c892f06523b046e78e690a4255140358f170246005a068c6d902863c340688eab0d663c5c294813281a3050c0378045057a24bc19492a101a2))) (q (ReplayFast.packedGroup 6 0x1b41d9825700023fcc14f829120563ec4374815b0e15008600283b300da29a45838b0508f20cec58584d719f62bba00acb0b163a2ce411a8000801b149406d400b8a4a0222004c3870eda02ca001c00b0ba500060188d0d1e8e0004736805d00123cfc0068f4905b2008400183d907be3cc496c8f430be602ea001c0311a1a002479f800d1e920a8c7a38021000239b402e8003002a1fdc3fe873d23263dbc04d8f310bda17cc8ba8f42800700c4686800d1e923d1c01080011cda017400180351e82008c2f98086804706d404d400d806234347a381351ea204c47a180451e8e00c468681351ea204c47a18009001a3d048c382cf1b8900260188d0d1e8e00a40108f490f4e00c46868f47005200847a4800d1e82002493a8d9b00463d0c8fc8ddd025e00bc70880011cda3d446ef8033051e0adc02483e91e6100ce0188d0d1e8e00a40108f49001a3d040118dc51e8500a60188d0d00463d0c7a38029005e38440118f431e8e3d2409080831e8100be0118f43006234340008e6d1e8e00bc7a48021001214dc7a080350d62138479880810dea00cc6ef809b118245b404a856300b60012019c02f1e923d1c0188d0d00463d0c01080090a6e3d0404880b8805f008c7a18f47006234340008e6d005e003403280091e821b1401980530ada3d3c93392a31e62171433e80e51ea2377c3a686df07d20424163878e805f008c7a180311a1a3d1c014c5391e8202440ae4023806234340008e6d00ba3d1c04585f30262026c7a888bf23d6023436c8022800300c4686805f1e8600047a3802f1e8200342a680291e9204c40028f510b3e02c4020405f9e8e00c4686802f1e8200340148f49008b14f4004402f80523d240188d0d1e8e00bc0148f490a860022017c08b24be3d0a014c0311a1a3d1c37c8029051e34c415184071e7e3d4498081311e8500a60358045005223bc017805e805301ac01480311a1a3d1c01080452a6e1ab47a58579001100a60188d0d1e8e008437c86d90db61b5c7a18f311ea214dc01482d9080d00be0188d0d005e366c2bd800880bf229c93580311a1a3d1c010805f1e62026c00a85ed22ea01847a1405f806234347a3802100be0052035c0450ac600c46868f4700423d0405580af006a1ac48ef9155012901160188d0d1e8e008437c80451e82154405580af023a384403584e11e6101ae01886f900d60b6496c8005039245d2057c0311a1a3d1c01086f9051e34c415182971e7d02ae37c80311a1a3d1c01085510dae14647a84045806234347a38021008a021e7a180838a6e0022035c1d9000901160188d0d00020012018c00900623d1c2a4853f0a8a3d247a18f4102423844041806b0be217cc0228f511cda37344974083806202ac2d0800480d73d1c01885491e9215147a0853f1e861b6404191df051e0484708892f1cda026c03580b6810700c47a388ed2326026a022cf470bda17cca178e6c80633d1c0188f43010e3d247a980450f5e3cfa022cf4700623d0c0438f4900fa3d043628f530f463d4400489111e620f84022886f051e4c147a640459e8e00c47a180871e9201f47a08f530f463d442f880450b8a211c8c98108806300244268f4c80033d1c000808a80471e9c7a44001801202d47a085431e8e008c2f98e6d015e01840418f490db200c479f82d90546101c79880bd11d223bc39e926b04d60054000802f022e366c0658ddc817b3d1c4688f591e9d00c60308f491e8e008c2f98e6d015e07647088031017e0a3c05e8014817f38447a480831e8e101c7988d310b2202f693588ef11a202e63d08f4e804702bc05a8f4100c2020c7a380230a8602e2011cf530a0e1e8c01140bb9e8e02e67a486d9013602de7c0808c815f02bc7a340b59e8e02bc283808309c615447a3879f1e9e02462e792b522b60242058c7a3005902be0988f5080cb00840068f4900ca3d02056c025006d027606c80368137148408340958a4247b2048c52102090236290850e80031484000400d8a620032045c52b0019021e294800c80fb148c00640218a6a0032007c775001d006e00d8020807312a401c407980a2147203bc18102890116362804480eb050c012406d8c0a004a034c87d02a62c2a032c6c5029d016e21b844b25ad015e0168036809f049401b40418b42167c01b4013804a004a01ec5090019009e0ac80e08047154c0ab800c803b05540064019806e006400290e30245006601385d3279e12440098037019a001407090e30932047c016960303a2453420e80bf0e2e02a40a4879d0115004e01b8125002600646d384d10cba595438b9591017d00661c18013006e04942458019064e2094215932f06f6019443640198916205c16d8013006e4ef408840138916006421484a9102e4edc0e080c72956004c09540198046006409c949c8033008c00e8037005a1a54092939500b2015c0929395000e086c2558779088600f405080192a6253c4a76806906ee0f9420d8cfc807b122c09287792b224e1438b808b00d9008e00e8037005a1a540929395064e50ec02b878d004615940929395005a110c3bc805709360c9c3d1803d00d24df4a69809c807b0c9ca7a92ed091602bc208800d009e0544690914c804700dc1b8801906e5007601b8125272a110c6a291a3091651749d981c3276a4eec331846908d61d4c02b91d70ef2) (q (ReplayFast.packedGroup 5 0x1c00a80011d8e009c8748471008602942778236800310d40004015800a000c01280110012001c027800106ae010c87440118e763b541b8946518c500260018005038210dc00893b703ce078c39d80171da9000e00284f50012004405380370006002c10d95f300b21ddc006851b0279002600284f5002a023c002817d01a20062002c4a9004a002400d800500da1e549c09153279e08442fc80552a95006e004801f004a00dc268804f034a01cc9dd8e03055a029487440098952070410893bb004a00dc004804f01b210dc0e081a9004a015c34a80090252049c0e0801b08060cf47658e610be63b3a00dc437038204fc01c40098382007c012803727764edc001800b086e01b410d8007035100160048025000a0344004801901fa0272004c00500a2012c002865b2426001487180510042006c92781f10cb6124410388c31e4a03c415380290ade167c2bd84690cc219dc004891500f600743d787a90165002633086770c76052c03f85c3003a1ebc0044021800a438c06880510cb6124410388c31e4a03c4154836b022600a4330844d0b0615bc2cf857b01c6040c011891500fe01a4010402380f6008c00e4005800a00bc01d86610ca200ac03b88fd040e03d4074822b008d00be00280d90159008e8fc80050b3e1774011856d00a619f4b074029805201c4497954911f900a63308915042a01bc231954e804740347ff807d204100867f18fe500fa3fa2005c025003e00dc0058125014a43a404f400b806e007c4368013012e0294011801f0052040406f93b70c5e0454044802101421cec9d8800b0d9607fc16d809904be018a014c01f013e008c10580888047004c00f809f0046040404b80a5082e007cb2b809e8047008405093b703be10dc011835701a9008e00f809f014a00fcb2b40218042004c04b4021804a00dc01180210202007c04f81c110da46f2011c01f013e0e44010810108ea04b49df965921d2022420a803f10da54341f280a303cd008600f809f0026025c20b9658802b007c00a8600803f009409b8036802b0cec06287d7003e001403a815b01a2005200fc005007a007c03a80d10266005200fc7db00ea3a5c2d5909b0e760c9c09c9006802b00b400f4001802a0cec00280150faa0ecc00085a306e90056000806d000a009401b80cd015200b43eb80e106ea107428d946500f2024c3d58073261100060368001004a00dc06680a9005a1f5c6be80e08003001403687d5076644f412b8001082a0cec00a80212cb22c62010c473082a595a000c0050faa44f403683b304ae008c583802100023fcc1d0839f207638fc3bb93830349008e00287d5227a) (ReplayFast.packedGroup 2 0x6b5015a04dc0028001000e0212000c327000a00b409e800101f6126c033873b001a000c93882c50d96146c49185570df2097c3ce87f1001e113c2cd4005895a04b40028019001100160968013009a0012004c013000b12b40528cfb0015000ead8814680030014af98009004a000c02780050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38560 : (runProg 6 (evenMask 217) (s38560,get4 s38560 0) p38560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h56 h63 h64 h79 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7649 u24 24),(R u1 Z3 1)⟩,⟨Z715,Z4425,Z715,Z715⟩,⟨Z1400,Z5419,Z1400,Z1400⟩,⟨Z2229,(R (R Z7194 u40 40) u80 80),Z2229,Z2229⟩⟩,⟨⟨(R u65 Z130 65),Z3614,(R Z7748 u108 108),(R u65 Z130 65)⟩,⟨Z981,Z4753,Z981,Z981⟩,⟨(R u93 Z1528 93),Z5618,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R (R Z7339 u24 24) u55 55),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z290,Z3843,Z290,Z290⟩,⟨(R Z1121 u24 24),(R Z4915 u12 12),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1761,(R (R Z6786 u80 80) u108 108),Z1761,Z1761⟩,⟨(R u124 Z2662 124),(R Z7455 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z486,(R Z4095 u12 12),Z486,Z486⟩,⟨(R u29 Z1267 29),Z5091,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R Z6932 u80 80),Z1967,Z1967⟩,⟨(R u126 Z2990 126),(R (R Z7542 u40 40) u55 55),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R (R (R Z7669 u24 24) u55 55) u108 108),(R u65 Z28 65)⟩,⟨Z797,Z4488,Z797,Z797⟩,⟨(R (R Z1438 u12 12) u60 60),Z5449,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7215 u24 24),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩⟩,⟨⟨Z180,Z3649,(R (R Z7778 u55 55) u108 108),Z180⟩,⟨Z1005,Z4800,Z1005,Z1005⟩,⟨(R u93 Z1580 93),Z5687,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z7402 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3883,Z329,Z329⟩,⟨Z1145,(R Z4959 u12 12),Z1145,Z1145⟩,⟨Z1818,Z6809,Z1818,Z1818⟩,⟨(R u56 Z2747 56),(R Z7477 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z506,Z4144,Z506,Z506⟩,⟨Z1322,Z5118,Z1322,Z1322⟩,⟨Z2069,(R Z6958 u64 64),Z2069,Z2069⟩,⟨(R u124 Z3082 124),(R Z7568 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z7689 u40 40),(R u1 Z45 1)⟩,⟨Z908,Z4533,Z908,Z908⟩,⟨(R u124 Z1454 124),Z5521,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2331 45),Z7239,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R (R Z7816 u40 40) u64 64),(R u65 Z221 65)⟩,⟨Z1029,Z4829,Z1029,Z1029⟩,⟨Z1643,Z5802,Z1643,Z1643⟩,⟨(R u113 Z2549 113),(R (R Z7419 u55 55) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z383,Z4010,Z383,Z383⟩,⟨Z1182,(R Z4985 u12 12),Z1182,Z1182⟩,⟨Z1854,(R Z6838 u64 64),Z1854,Z1854⟩,⟨(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R Z7502 u24 24),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z4258,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z7015 u40 40) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7594,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R Z7723 u55 55),(R u1 Z92 1)⟩,⟨Z941,Z4674,Z941,Z941⟩,⟨(R (R u29 Z1483 29) u61 61),Z5566,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7295 u24 24) u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z268,Z3764,Z268,Z268⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6724 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7436 u40 40) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z429,(R Z4064 u12 12),Z429,Z429⟩,⟨Z1235,(R Z5023 u12 12),Z1235,Z1235⟩,⟨(R Z1920 u103 103),(R Z6857 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7520,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4326,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1369,Z5358,Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R Z7107 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R (R Z7629 u55 55) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R (R Z7653 u24 24) u108 108),(R u1 Z11 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4436,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨Z2235,(R (R Z7198 u55 55) u80 80),Z2235,Z2235⟩⟩,⟨⟨(R Z162 u12 12),Z3619,(R Z7752 u108 108),(R Z162 u12 12)⟩,⟨Z985,Z4757,Z985,Z985⟩,⟨(R u93 Z1532 93),Z5633,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2499 49),(R Z7352 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z294,Z3850,Z294,Z294⟩,⟨Z1128,(R Z4940 u12 12),Z1128,Z1128⟩,⟨(R u39 Z1770 39),(R Z6791 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z2674 124),(R (R (R Z7461 u40 40) u80 80) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z492,(R Z4101 u12 12),Z492,Z492⟩,⟨(R u93 Z1292 93),Z5097,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R Z6937 u80 80),Z1972,Z1972⟩,⟨(R u63 Z3011 63),(R Z7546 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z7675 u24 24),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4514,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1442,Z5458,Z1442,Z1442⟩,⟨(R u45 Z2306 45),(R Z7223 u55 55),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z184,Z3677,(R Z7786 u64 64),Z184⟩,⟨Z1017,Z4807,Z1017,Z1017⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5710,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2521 113),(R Z7406 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3974 u12 12),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1160,(R Z4967 u12 12),Z1160,Z1160⟩,⟨Z1826,(R Z6818 u24 24),Z1826,Z1826⟩,⟨(R u126 Z2769 126),(R (R Z7484 u55 55) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z510,Z4150,Z510,Z510⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6974 u24 24) u40 40),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3089 124),(R Z7572 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7697 u40 40),(R u65 Z65 65)⟩,⟨Z923,Z4564,Z923,Z923⟩,⟨(R u124 Z1458 124),Z5526,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2338 45),(R Z7247 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7826 u64 64) u108 108),(R u65 Z233 65)⟩,⟨Z1033,Z4838,Z1033,Z1033⟩,⟨Z1654,(R (R Z6301 u24 24) u80 80),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R (R Z7424 u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z391,Z4027,Z391,Z391⟩,⟨Z1193,(R Z4995 u12 12),Z1193,Z1193⟩,⟨Z1863,Z6842,Z1863,Z1863⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R Z7506 u24 24),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z548,Z4271,Z548,Z548⟩,⟨Z1352,Z5172,Z1352,Z1352⟩,⟨Z2139,(R Z7031 u55 55),Z2139,Z2139⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7601 u55 55),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R (R Z7729 u55 55) u64 64),(R u1 Z102 1)⟩,⟨Z958,(R Z4735 u12 12),Z958,Z958⟩,⟨(R u93 Z1489 93),Z5589,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2457 u40 40) u47 47),(R (R Z7303 u55 55) u80 80),(R (R Z2457 u40 40) u47 47),(R (R Z2457 u40 40) u47 47)⟩⟩,⟨⟨Z275,Z3793,Z275,Z275⟩,⟨(R u93 Z1088 93),Z4883,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1730,(R Z6749 u80 80),Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R (R Z7440 u55 55) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4071 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,(R Z5042 u12 12),Z1244,Z1244⟩,⟨(R Z1946 u40 40),(R Z6863 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7524 u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4350,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1380,Z5367,Z1380,Z1380⟩,⟨Z2187,(R Z7127 u64 64),Z2187,Z2187⟩,⟨Z3325,(R (R Z7636 u24 24) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7658 u24 24),(R u65 Z20 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4447,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R Z7203 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z166 u12 12),Z3635,(R Z7762 u64 64),(R Z166 u12 12)⟩,⟨Z991,Z4762,Z991,Z991⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5656,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2508 113),(R (R Z7376 u40 40) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3857,Z298,Z298⟩,⟨Z1134,(R Z4945 u12 12),Z1134,Z1134⟩,⟨Z1799,Z6797,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z7466 u40 40) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨Z1976,(R Z6941 u80 80),Z1976,Z1976⟩,⟨(R u124 Z3028 124),(R Z7550 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R Z7681 u24 24) u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1446 124),Z5488,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),(R Z7228 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z188,Z3686,(R (R Z7798 u40 40) u108 108),Z188⟩,⟨Z1021,Z4815,Z1021,Z1021⟩,⟨(R Z1627 u24 24),Z5719,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2525 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z355,Z3980,Z355,Z355⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z4972 u12 12),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1833,(R Z6823 u24 24),Z1833,Z1833⟩,⟨(R u126 Z2780 126),(R Z7489 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4163,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1332,Z5132,Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R Z6988 u55 55),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,Z7703,(R u65 Z69 65)⟩,⟨Z928,Z4595,Z928,Z928⟩,⟨(R u29 Z1469 29),Z5535,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R (R Z7277 u64 64) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z257,Z3739,(R Z7844 u55 55),Z257⟩,⟨Z1037,Z4844,Z1037,Z1037⟩,⟨(R Z1658 u80 80),(R (R Z6477 u24 24) u55 55),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4032,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1198,(R Z5003 u12 12),Z1198,Z1198⟩,⟨(R Z1868 u108 108),(R Z6848 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2916 u61 61),(R Z7510 u24 24),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u79 Z556 79),Z4290,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1356,Z5317,Z1356,Z1356⟩,⟨Z2151,(R (R Z7070 u24 24) u80 80),Z2151,Z2151⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7611 u40 40) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3586,(R Z7734 u108 108),(R u65 Z116 65)⟩,⟨Z967,(R Z4739 u12 12),Z967,Z967⟩,⟨Z1500,Z5599,Z1500,Z1500⟩,⟨Z2469,(R Z7312 u40 40),Z2469,Z2469⟩⟩,⟨⟨Z282,Z3800,Z282,Z282⟩,⟨Z1102,(R Z4906 u12 12),Z1102,Z1102⟩,⟨Z1737,Z6761,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R (R Z7445 u40 40) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R Z4078 u12 12),Z459,Z459⟩,⟨(R Z1251 u120 120),Z5077,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1956,(R (R Z6868 u64 64) u108 108),Z1956,Z1956⟩,⟨(R u126 Z2979 126),(R Z7532 u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z682,Z4378,Z682,Z682⟩,⟨Z1384,Z5376,Z1384,Z1384⟩,⟨Z2197,(R Z7176 u24 24),Z2197,Z2197⟩,⟨Z3335,(R Z7641 u24 24),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R (R (R Z7663 u24 24) u40 40) u55 55),(R u65 Z24 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4452,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1415,Z5443,Z1415,Z1415⟩,⟨Z2247,Z7210,Z2247,Z2247⟩⟩,⟨⟨Z175,Z3642,(R Z7770 u40 40),Z175⟩,⟨Z998,Z4788,Z998,Z998⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5667,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R Z7398 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3875,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1140,(R Z4953 u12 12),Z1140,Z1140⟩,⟨(R Z1813 u103 103),Z6804,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2737 56),(R (R Z7471 u80 80) u108 108),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,⟨Z1315,Z5110,Z1315,Z1315⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R Z6945 u64 64) u80 80),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨(R u124 Z3035 124),(R Z7561 u55 55),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7685 u24 24),(R u1 Z41 1)⟩,⟨Z904,Z4529,Z904,Z904⟩,⟨Z1450,Z5511,Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R (R Z7234 u24 24) u55 55),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3718,(R (R Z7807 u40 40) u64 64),Z192⟩,⟨Z1025,Z4821,Z1025,Z1025⟩,⟨(R (R Z1631 u24 24) u64 64),Z5738,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7414 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4002,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1177,(R Z4980 u12 12),Z1177,Z1177⟩,⟨Z1847,Z6829,Z1847,Z1847⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7494 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),Z4170,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1342,Z5141,Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R (R Z7009 u40 40) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z3195 126),Z7586,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R (R Z7714 u55 55) u108 108),Z88⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨(R u29 Z1474 29),Z5545,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7289 u55 55) u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z263,Z3759,(R Z7849 u55 55),Z263⟩,⟨Z1041,Z4853,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6649 u64 64) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7432 u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4058 u12 12),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,(R Z5014 u12 12),Z1229,Z1229⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6853,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2939 113),(R Z7514 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4314,Z594,Z594⟩,⟨Z1360,Z5335,Z1360,Z1360⟩,⟨Z2159,(R (R Z7078 u55 55) u80 80),Z2159,Z2159⟩,⟨(R u126 Z3306 126),(R (R Z7617 u64 64) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R (R Z7741 u40 40) u108 108),(R u65 Z126 65)⟩,⟨Z971,(R Z4744 u12 12),Z971,Z971⟩,⟨(R u29 Z1505 29),Z5608,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z7323,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨(R Z1116 u24 24),(R Z4910 u12 12),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1755,(R Z6780 u80 80),Z1755,Z1755⟩,⟨Z2628,(R Z7450 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z481 u12 12),(R Z4086 u12 12),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1255 29),Z5083,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,(R (R Z6880 u55 55) u64 64),Z1962,Z1962⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7538 u64 64),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z694,Z4402,Z694,Z694⟩,⟨Z1391,Z5397,Z1391,Z1391⟩,⟨Z2209,(R (R Z7190 u24 24) u80 80),Z2209,Z2209⟩,⟨Z3352,(R (R Z7645 u24 24) u108 108),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7650 u24 24),(R u1 Z5 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z4426,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1402,Z5420,Z1402,Z1402⟩,⟨Z2230,(R (R Z7195 u80 80) u108 108),Z2230,Z2230⟩⟩,⟨⟨Z141,Z3615,(R Z7749 u108 108),Z141⟩,⟨Z982,Z4754,Z982,Z982⟩,⟨(R u93 Z1529 93),Z5619,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),(R Z7341 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z291,Z3847,Z291,Z291⟩,⟨Z1122,(R Z4916 u12 12),Z1122,Z1122⟩,⟨Z1762,(R Z6787 u80 80),Z1762,Z1762⟩,⟨(R u124 Z2663 124),(R (R Z7457 u55 55) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z488,(R Z4096 u12 12),Z488,Z488⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R Z6933 u80 80),Z1968,Z1968⟩,⟨(R u126 Z2991 126),(R Z7543 u40 40),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R (R Z7670 u24 24) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z798 u12 12) u15 15),Z4494,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5454,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7216,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩⟩,⟨⟨Z181,Z3651,(R Z7779 u108 108),Z181⟩,⟨Z1009,Z4802,Z1009,Z1009⟩,⟨(R u93 Z1581 93),Z5688,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R (R Z7403 u40 40) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1146,(R Z4960 u12 12),Z1146,Z1146⟩,⟨Z1820,(R Z6811 u108 108),Z1820,Z1820⟩,⟨(R u56 Z2750 56),(R (R Z7479 u55 55) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z507,Z4146,Z507,Z507⟩,⟨Z1323,Z5120,Z1323,Z1323⟩,⟨Z2071,(R Z6959 u24 24),Z2071,Z2071⟩,⟨(R u124 Z3083 124),(R Z7569 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7690 u108 108),(R u65 Z62 65)⟩,⟨Z920,Z4534,Z920,Z920⟩,⟨(R u124 Z1455 124),Z5522,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),(R Z7244 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R (R Z7817 u40 40) u64 64),(R u65 Z226 65)⟩,⟨Z1030,Z4831,Z1030,Z1030⟩,⟨Z1647,(R Z6013 u55 55),Z1647,Z1647⟩,⟨(R u113 Z2550 113),(R Z7420 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z385,Z4011,Z385,Z385⟩,⟨Z1183,(R Z4986 u12 12),Z1183,Z1183⟩,⟨Z1856,Z6839,Z1856,Z1856⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R Z7503 u24 24),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u79 Z545 79),Z4262,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1348,Z5158,Z1348,Z1348⟩,⟨Z2133,(R (R Z7021 u64 64) u108 108),Z2133,Z2133⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7596 u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z7725,(R u1 Z99 1)⟩,⟨Z944,Z4675,Z944,Z944⟩,⟨(R u93 Z1484 93),Z5567,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7298 u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z269,Z3765,Z269,Z269⟩,⟨(R u93 Z1077 93),Z4869,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z6729,Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R (R Z7437 u80 80) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4066 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,(R Z5024 u12 12),Z1238,Z1238⟩,⟨Z1924,(R (R Z6859 u40 40) u55 55),Z1924,Z1924⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7521 u64 64),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4327,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1370,Z5363,Z1370,Z1370⟩,⟨(R Z2184 u108 108),(R Z7116 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3320,(R Z7633 u24 24),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,(R Z7654 u24 24),(R u1 Z12 1)⟩,⟨(R Z722 u77 77),Z4442,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1408,Z5431,Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R Z7199 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R Z163 u12 12),Z3620,(R (R Z7753 u64 64) u108 108),(R Z163 u12 12)⟩,⟨Z986,Z4758,Z986,Z986⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5638,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2505 49),(R Z7361 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨Z1131,(R Z4941 u12 12),Z1131,Z1131⟩,⟨(R u39 Z1782 39),(R (R Z6792 u64 64) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2677 u120 120),(R (R Z7462 u40 40) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z495,(R Z4102 u12 12),Z495,Z495⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z6938 u40 40) u80 80),Z1973,Z1973⟩,⟨(R u63 Z3012 63),(R Z7547 u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R (R Z7677 u24 24) u64 64),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1443 124),Z5459,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2310 45),Z7224,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z185,Z3680,Z7789,Z185⟩,⟨Z1018,Z4808,Z1018,Z1018⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5711,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2522,(R (R Z7407 u55 55) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z349 u103 103),(R Z3975 u12 12),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1165,(R Z4968 u12 12),Z1165,Z1165⟩,⟨Z1827,(R Z6819 u24 24),Z1827,Z1827⟩,⟨Z2770,(R (R (R Z7485 u55 55) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z511,Z4152,Z511,Z511⟩,⟨Z1328,Z5128,Z1328,Z1328⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6976 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3091 124),(R (R Z7574 u24 24) u55 55),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7698 u108 108),(R u65 Z66 65)⟩,⟨Z924,Z4568,Z924,Z924⟩,⟨(R u124 Z1459 124),Z5527,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R Z7256 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3735,(R Z7830 u108 108),(R Z244 u77 77)⟩,⟨Z1034,Z4839,Z1034,Z1034⟩,⟨(R Z1655 u80 80),(R (R Z6333 u55 55) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z7425 u24 24) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z392,Z4028,Z392,Z392⟩,⟨Z1195,(R Z4996 u12 12),Z1195,Z1195⟩,⟨(R Z1865 u108 108),Z6845,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2893,(R Z7507 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z550 79),Z4275,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1353,Z5173,Z1353,Z1353⟩,⟨Z2140,Z7039,Z2140,Z2140⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7602,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,Z7730,(R u1 Z103 1)⟩,⟨Z959,(R Z4736 u12 12),Z959,Z959⟩,⟨(R u93 Z1490 93),Z5591,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u47 47) u64 64),(R Z7305 u80 80),(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨Z1091,Z4884,Z1091,Z1091⟩,⟨Z1734,(R Z6752 u24 24),Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R Z7441 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,Z5073,Z1248,Z1248⟩,⟨(R Z1948 u40 40),(R (R Z6865 u55 55) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7526,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4351,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1381,Z5368,Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z7150 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,(R Z7637 u24 24),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3405,(R (R Z7659 u24 24) u64 64),(R u65 Z21 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4448,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1412,Z5436,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z7206,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z167 u12 12),Z3637,(R Z7763 u55 55),(R Z167 u12 12)⟩,⟨Z992,Z4763,Z992,Z992⟩,⟨Z1553,Z5657,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z7379 u55 55) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z299,Z3861,Z299,Z299⟩,⟨Z1135,(R Z4946 u12 12),Z1135,Z1135⟩,⟨Z1800,(R Z6798 u40 40),Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨Z1309,Z5106,Z1309,Z1309⟩,⟨(R u39 Z1990 39),(R (R Z6942 u55 55) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3029 124),(R (R Z7551 u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,(R (R Z7682 u24 24) u55 55),(R u1 Z38 1)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨Z1447,Z5489,Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R Z7229 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3688,(R (R Z7800 u40 40) u108 108),Z189⟩,⟨Z1022,Z4817,Z1022,Z1022⟩,⟨(R (R Z1628 u24 24) u64 64),Z5720,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7411 u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z358,Z3986,Z358,Z358⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z4973 u12 12),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1834,(R Z6826 u24 24),Z1834,Z1834⟩,⟨(R Z2783 u120 120),Z7490,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4164,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1335,Z5133,Z1335,Z1335⟩,⟨(R u45 Z2089 45),(R Z6991 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7579,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R Z7704 u64 64),(R u65 Z70 65)⟩,⟨Z929,Z4596,Z929,Z929⟩,⟨(R u29 Z1470 29),Z5536,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z7285,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z259,Z3741,Z7846,Z259⟩,⟨Z1038,Z4849,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6485 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4050 u12 12),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1199,(R Z5005 u12 12),Z1199,Z1199⟩,⟨(R Z1869 u108 108),(R Z6849 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4292,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1357,Z5320,Z1357,Z1357⟩,⟨Z2152,(R Z7071 u80 80),Z2152,Z2152⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7612 u108 108),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7735,(R u65 Z117 65)⟩,⟨Z968,(R Z4740 u12 12),Z968,Z968⟩,⟨(R u29 Z1501 29),Z5601,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,(R Z7313 u108 108),Z2475,Z2475⟩⟩,⟨⟨Z283,Z3813,Z283,Z283⟩,⟨Z1105,(R Z4907 u12 12),Z1105,Z1105⟩,⟨Z1749,(R Z6763 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R (R Z7446 u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,(R Z4079 u12 12),Z465,Z465⟩,⟨(R Z1252 u120 120),Z5078,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1957,Z6876,Z1957,Z1957⟩,⟨Z2982,(R Z7535 u55 55),Z2982,Z2982⟩⟩,⟨⟨Z688,Z4379,Z688,Z688⟩,⟨Z1385,Z5377,Z1385,Z1385⟩,⟨Z2198,Z7177,Z2198,Z2198⟩,⟨Z3337,(R (R Z7642 u24 24) u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R Z7664 u24 24) u40 40),(R u65 Z25 65)⟩,⟨Z791,Z4470,Z791,Z791⟩,⟨Z1418,Z5444,Z1418,Z1418⟩,⟨Z2253,(R Z7211 u55 55),Z2253,Z2253⟩⟩,⟨⟨Z176,Z3644,(R (R Z7772 u40 40) u55 55),Z176⟩,⟨Z999,Z4789,Z999,Z999⟩,⟨(R u29 Z1564 29),Z5673,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3880,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1142,(R Z4954 u12 12),Z1142,Z1142⟩,⟨(R Z1814 u103 103),(R Z6805 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2738 56),(R (R Z7472 u80 80) u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨Z1316,Z5115,Z1316,Z1316⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R Z6947 u24 24),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨(R Z3051 u127 127),(R Z7562 u55 55),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z7686 u24 24) u64 64),(R u1 Z42 1)⟩,⟨Z905,Z4530,Z905,Z905⟩,⟨Z1451,Z5512,Z1451,Z1451⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7235 u24 24),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z193,Z3719,(R Z7810 u40 40),Z193⟩,⟨Z1026,Z4826,Z1026,Z1026⟩,⟨(R (R Z1632 u24 24) u64 64),Z5774,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7415 u40 40) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4006,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1179,(R Z4981 u12 12),Z1179,Z1179⟩,⟨Z1848,Z6830,Z1848,Z1848⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7497 u55 55),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z541,Z4171,Z541,Z541⟩,⟨Z1343,Z5142,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z7011 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z3198 126),(R Z7587 u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R Z7715 u108 108),(R u1 Z89 1)⟩,⟨Z933,Z4652,Z933,Z933⟩,⟨(R u29 Z1475 29),Z5546,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z7290,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z264,Z3761,Z264,Z264⟩,⟨Z1042,Z4854,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6681,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,(R Z4059 u12 12),Z406,Z406⟩,⟨Z1230,(R Z5015 u12 12),Z1230,Z1230⟩,⟨(R u109 Z1905 109),Z6854,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2942 u125 125),(R Z7515 u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z599,Z4318,Z599,Z599⟩,⟨Z1362,Z5342,Z1362,Z1362⟩,⟨Z2171,(R Z7080 u80 80),Z2171,Z2171⟩,⟨(R u124 Z3309 124),Z7625,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7742 u40 40),(R u65 Z127 65)⟩,⟨Z972,(R Z4745 u12 12),Z972,Z972⟩,⟨(R u29 Z1506 29),Z5610,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7328 u55 55),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z287,Z3829,Z287,Z287⟩,⟨(R Z1117 u24 24),(R Z4911 u12 12),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1756,(R (R Z6781 u24 24) u80 80),Z1756,Z1756⟩,⟨(R u56 Z2635 56),(R Z7451 u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4087 u12 12),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1260 29),Z5088,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,(R Z6882 u64 64),Z1963,Z1963⟩,⟨(R u124 Z2987 124),(R (R Z7539 u40 40) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z695,Z4403,Z695,Z695⟩,⟨Z1394,Z5398,Z1394,Z1394⟩,⟨(R Z2211 u47 47),(R Z7191 u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3353,(R Z7646 u24 24),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7651 u24 24) u64 64),(R u1 Z9 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z4427,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1403,Z5424,Z1403,Z1403⟩,⟨Z2232,(R Z7196 u80 80),Z2232,Z2232⟩⟩,⟨⟨Z147,Z3617,(R (R Z7750 u55 55) u108 108),Z147⟩,⟨Z983,Z4755,Z983,Z983⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5620,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2494 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z292,Z3848,Z292,Z292⟩,⟨Z1124,(R Z4937 u12 12),Z1124,Z1124⟩,⟨Z1763,(R (R Z6789 u55 55) u80 80),Z1763,Z1763⟩,⟨(R u124 Z2668 124),(R Z7459 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,(R Z4098 u12 12),Z489,Z489⟩,⟨(R u93 Z1286 93),Z5095,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z6934 u24 24) u80 80),Z1969,Z1969⟩,⟨Z2992,(R Z7544 u40 40),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R (R Z7671 u24 24) u108 108),(R u65 Z30 65)⟩,⟨(R (R Z802 u12 12) u15 15),Z4495,(R (R Z802 u12 12) u15 15),(R (R Z802 u12 12) u15 15)⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z7218,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3672,(R Z7780 u108 108),Z182⟩,⟨(R Z1010 u24 24),Z4803,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5693,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2518 113),(R (R Z7404 u80 80) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1147,(R Z4961 u12 12),Z1147,Z1147⟩,⟨Z1821,(R Z6814 u55 55),Z1821,Z1821⟩,⟨(R Z2759 u62 62),(R Z7481 u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z508,Z4147,Z508,Z508⟩,⟨Z1324,Z5121,Z1324,Z1324⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6972 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),(R (R Z7570 u24 24) u40 40),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7694,(R u65 Z63 65)⟩,⟨Z921,Z4535,Z921,Z921⟩,⟨Z1456,Z5523,Z1456,Z1456⟩,⟨(R u45 Z2334 45),Z7245,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3730,(R (R Z7819 u55 55) u108 108),(R u65 Z227 65)⟩,⟨Z1031,Z4832,Z1031,Z1031⟩,⟨Z1650,(R Z6025 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2551 113),(R Z7421 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,⟨Z1184,(R Z4991 u12 12),Z1184,Z1184⟩,⟨Z1857,(R Z6840 u40 40),Z1857,Z1857⟩,⟨(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56),(R (R Z7504 u24 24) u40 40),(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56),(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56)⟩⟩,⟨⟨Z546,Z4266,Z546,Z546⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2136,Z7029,Z2136,Z2136⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7597 u40 40),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R Z7726 u64 64),(R u1 Z100 1)⟩,⟨Z954,Z4676,Z954,Z954⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7299 u40 40) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z270,Z3771,Z270,Z270⟩,⟨(R u93 Z1082 93),Z4870,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R Z6730 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z7438 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4067 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,(R Z5036 u12 12),Z1239,Z1239⟩,⟨Z1943,(R Z6861 u40 40),Z1943,Z1943⟩,⟨(R Z2970 u60 60),Z7522,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4343,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1374,Z5364,Z1374,Z1374⟩,⟨(R Z2185 u108 108),(R (R Z7117 u24 24) u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3323,(R Z7634 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R Z7656 u24 24) u55 55),(R u1 Z18 1)⟩,⟨(R u79 Z767 79),Z4443,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R Z7200 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z164,Z3632,(R Z7758 u64 64),Z164⟩,⟨Z988,Z4759,Z988,Z988⟩,⟨(R u93 Z1534 93),Z5653,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R Z7369 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨Z1132,(R Z4942 u12 12),Z1132,Z1132⟩,⟨(R u39 Z1783 39),(R Z6794 u24 24),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2708 113),(R (R (R Z7464 u40 40) u55 55) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,(R Z4103 u12 12),Z496,Z496⟩,⟨(R u93 Z1299 93),Z5103,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,(R (R Z6939 u80 80) u108 108),Z1974,Z1974⟩,⟨(R u63 Z3018 63),(R (R Z7548 u55 55) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R (R Z7678 u24 24) u55 55),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1444,Z5475,Z1444,Z1444⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7226 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z186,Z3682,(R Z7795 u64 64),Z186⟩,⟨Z1019,Z4813,Z1019,Z1019⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z7408 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,(R Z3976 u12 12),Z353,Z353⟩,⟨(R Z1169 u24 24),(R Z4969 u12 12),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1828,(R (R Z6821 u24 24) u40 40),Z1828,Z1828⟩,⟨(R u126 Z2777 126),(R Z7486 u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨Z1329,Z5129,Z1329,Z1329⟩,⟨(R Z2082 u120 120),(R (R Z6978 u24 24) u55 55),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3093 124),(R Z7575 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,(R Z7701 u55 55),(R u65 Z67 65)⟩,⟨Z926,Z4570,Z926,Z926⟩,⟨Z1460,Z5532,Z1460,Z1460⟩,⟨(R u109 Z2357 109),(R (R Z7268 u40 40) u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7831 u64 64) u108 108),Z247⟩,⟨Z1035,Z4842,Z1035,Z1035⟩,⟨(R Z1656 u80 80),(R Z6341 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2555 113),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z395,Z4030,Z395,Z395⟩,⟨Z1196,(R Z4997 u12 12),Z1196,Z1196⟩,⟨(R Z1866 u108 108),Z6846,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7508 u24 24) u55 55),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4278,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1354,Z5178,Z1354,Z1354⟩,⟨Z2145,(R Z7053 u80 80),Z2145,Z2145⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7603,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R Z7731 u64 64),(R u1 Z104 1)⟩,⟨Z960,(R Z4737 u12 12),Z960,Z960⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u40 40) u47 47) u64 64),(R Z7308 u24 24),(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R (R Z2459 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z277,Z3797,Z277,Z277⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨Z1735,(R Z6757 u108 108),Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7442 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4074 u12 12),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1249 u120 120),Z5074,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1951,(R Z6866 u108 108),Z1951,Z1951⟩,⟨(R u124 Z2976 124),(R Z7530 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4352,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1382,Z5373,Z1382,Z1382⟩,⟨Z2189,Z7165,Z2189,Z2189⟩,⟨Z3328,(R (R Z7639 u24 24) u55 55),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3410,(R (R (R Z7660 u24 24) u40 40) u108 108),(R u65 Z22 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4450,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨Z2243,(R Z7207 u40 40),Z2243,Z2243⟩⟩,⟨⟨Z172,Z3639,(R Z7767 u64 64),Z172⟩,⟨Z993,Z4786,Z993,Z993⟩,⟨(R u29 Z1554 29),Z5658,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1137,(R Z4947 u12 12),Z1137,Z1137⟩,⟨Z1811,(R Z6799 u108 108),Z1811,Z1811⟩,⟨(R Z2731 u125 125),(R (R Z7468 u80 80) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,⟨Z1310,Z5108,Z1310,Z1310⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R Z6943 u80 80),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨(R u124 Z3033 124),Z7559,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3471,(R (R Z7683 u24 24) u55 55),(R u1 Z39 1)⟩,⟨Z894,Z4527,Z894,Z894⟩,⟨(R u124 Z1448 124),Z5494,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2318 109),(R (R Z7231 u24 24) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z190,Z3708,(R (R (R Z7802 u40 40) u64 64) u108 108),Z190⟩,⟨Z1023,Z4819,Z1023,Z1023⟩,⟨(R Z1629 u64 64),Z5732,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2527 49),(R Z7412 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z364,Z3994,Z364,Z364⟩,⟨(R (R Z1173 u24 24) u55 55),(R Z4974 u12 12),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1838,(R Z6827 u24 24),Z1838,Z1838⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7491,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4166,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1336,Z5138,Z1336,Z1336⟩,⟨(R u45 Z2090 45),Z6996,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7584 u55 55),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R (R Z7708 u40 40) u55 55),(R u65 Z71 65)⟩,⟨Z930,Z4602,Z930,Z930⟩,⟨(R u29 Z1471 29),Z5537,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7287 u55 55),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z261,Z3756,(R Z7847 u64 64),Z261⟩,⟨Z1039,Z4850,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6613 u40 40) u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R (R Z7430 u24 24) u55 55) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z402,(R Z4051 u12 12),Z402,Z402⟩,⟨Z1200,(R Z5006 u12 12),Z1200,Z1200⟩,⟨(R Z1870 u108 108),Z6850,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2928 113),Z7512,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,Z4294,Z562,Z562⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨Z2156,(R Z7073 u80 80),Z2156,Z2156⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7614 u55 55) u108 108),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R Z7737 u55 55),(R u65 Z118 65)⟩,⟨Z969,(R Z4741 u12 12),Z969,Z969⟩,⟨(R u29 Z1502 29),Z5602,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7318,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨Z1113,(R Z4908 u12 12),Z1113,Z1113⟩,⟨Z1750,(R Z6778 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2617 113),(R Z7448 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,(R Z4080 u12 12),Z476,Z476⟩,⟨(R Z1253 u120 120),Z5079,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1960,(R Z6877 u64 64),Z1960,Z1960⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7536,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z692,Z4386,Z692,Z692⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨Z2199,(R Z7188 u80 80),Z2199,Z2199⟩,⟨Z3339,(R Z7643 u24 24),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z26 65)⟩,⟨Z792,Z4471,Z792,Z792⟩,⟨Z1424,Z5447,Z1424,Z1424⟩,⟨(R (R Z2265 u12 12) u60 60),Z7212,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩⟩,⟨⟨Z177,Z3645,(R (R Z7775 u40 40) u64 64),Z177⟩,⟨Z1003,Z4794,Z1003,Z1003⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5674,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R Z7400 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3881,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1143,(R Z4955 u12 12),Z1143,Z1143⟩,⟨Z1815,(R Z6806 u24 24),Z1815,Z1815⟩,⟨Z2744,(R (R (R Z7473 u64 64) u80 80) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z504,Z4140,Z504,Z504⟩,⟨Z1318,Z5116,Z1318,Z1318⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),(R Z6951 u40 40),(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u124 Z3079 124),(R (R Z7563 u55 55) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7687 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z906,Z4531,Z906,Z906⟩,⟨(R u124 Z1452 124),Z5515,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,(R Z7236 u24 24),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3722,(R (R Z7811 u40 40) u64 64),Z194⟩,⟨Z1027,Z4827,Z1027,Z1027⟩,⟨Z1637,Z5796,Z1637,Z1637⟩,⟨(R u49 Z2531 49),(R (R Z7416 u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z4007,Z380,Z380⟩,⟨Z1180,(R Z4982 u12 12),Z1180,Z1180⟩,⟨Z1850,(R Z6832 u108 108),Z1850,Z1850⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7498,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z542,Z4172,Z542,Z542⟩,⟨Z1344,Z5143,Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z7012 u40 40) u55 55),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z3199 126),Z7588,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R (R Z7717 u64 64) u108 108),(R u1 Z90 1)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨(R u29 Z1477 29),Z5553,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7291 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z265,Z3762,Z265,Z265⟩,⟨(R u29 Z1044 29),Z4859,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6697 u55 55) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7434 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4062 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1232,(R Z5016 u12 12),Z1232,Z1232⟩,⟨(R u109 Z1906 109),(R Z6855 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2946,(R Z7518 u55 55),Z2946,Z2946⟩⟩,⟨⟨Z605,Z4320,Z605,Z605⟩,⟨Z1365,Z5347,Z1365,Z1365⟩,⟨Z2180,(R Z7083 u24 24),Z2180,Z2180⟩,⟨Z3317,(R Z7626 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R Z7743 u40 40),(R u65 Z128 65)⟩,⟨Z979,(R Z4746 u12 12),Z979,Z979⟩,⟨(R u29 Z1508 29),Z5611,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7332 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨(R Z1118 u24 24),(R Z4912 u12 12),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1759,(R Z6782 u80 80),Z1759,Z1759⟩,⟨(R u56 Z2647 56),(R (R Z7453 u40 40) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4088 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1261 29),Z5089,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1965,(R Z6902 u80 80),Z1965,Z1965⟩,⟨(R u124 Z2988 124),(R Z7540 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z696,Z4404,Z696,Z696⟩,⟨Z1395,Z5403,Z1395,Z1395⟩,⟨(R Z2212 u47 47),(R Z7192 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3355,(R Z7647 u24 24),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R (R Z7652 u24 24) u40 40),(R u1 Z10 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4430,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1406,Z5425,Z1406,Z1406⟩,⟨Z2233,(R Z7197 u80 80),Z2233,Z2233⟩⟩,⟨⟨Z148,Z3618,(R Z7751 u108 108),Z148⟩,⟨Z984,Z4756,Z984,Z984⟩,⟨(R u93 Z1531 93),Z5632,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R Z7349 u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z293,Z3849,Z293,Z293⟩,⟨Z1125,(R Z4939 u12 12),Z1125,Z1125⟩,⟨Z1765,(R Z6790 u80 80),Z1765,Z1765⟩,⟨(R u124 Z2669 124),(R (R Z7460 u64 64) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z491,(R Z4099 u12 12),Z491,Z491⟩,⟨(R u93 Z1287 93),Z5096,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,(R Z6935 u80 80),Z1971,Z1971⟩,⟨Z2999,(R (R Z7545 u40 40) u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1441,Z5457,Z1441,Z1441⟩,⟨(R u45 Z2301 45),(R Z7220 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z183,Z3675,(R (R Z7781 u64 64) u108 108),Z183⟩,⟨Z1016,Z4806,Z1016,Z1016⟩,⟨(R u93 Z1590 93),Z5708,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z7405 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1148,(R Z4966 u12 12),Z1148,Z1148⟩,⟨Z1822,(R Z6817 u64 64),Z1822,Z1822⟩,⟨(R u126 Z2768 126),(R (R Z7483 u55 55) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨Z1325,Z5122,Z1325,Z1325⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6973 u24 24),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3087 124),(R (R Z7571 u24 24) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R Z7696 u64 64),(R u65 Z64 65)⟩,⟨Z922,Z4536,Z922,Z922⟩,⟨(R u124 Z1457 124),Z5525,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2336 45),Z7246,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3732,(R Z7825 u108 108),(R u65 Z232 65)⟩,⟨Z1032,Z4833,Z1032,Z1032⟩,⟨(R Z1653 u80 80),Z6037,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z7423 u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z389,Z4024,Z389,Z389⟩,⟨Z1186,(R Z4993 u12 12),Z1186,Z1186⟩,⟨Z1860,(R Z6841 u108 108),Z1860,Z1860⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z7505 u24 24) u108 108),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z547,Z4270,Z547,Z547⟩,⟨Z1350,Z5160,Z1350,Z1350⟩,⟨Z2138,(R Z7030 u64 64),Z2138,Z2138⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7598 u108 108),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R Z7728 u55 55),(R u1 Z101 1)⟩,⟨Z957,(R Z4733 u12 12),Z957,Z957⟩,⟨(R u93 Z1486 93),Z5587,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z7300 u80 80) u108 108),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z272,Z3773,Z272,Z272⟩,⟨(R u93 Z1083 93),Z4871,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1729,(R Z6747 u64 64),Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R Z7439 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4070 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R Z5037 u12 12),Z1241,Z1241⟩,⟨(R Z1945 u40 40),(R (R Z6862 u40 40) u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2971 u62 62),(R Z7523 u40 40),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4349,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1375,Z5366,Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R Z7124 u55 55),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3324,(R (R Z7635 u24 24) u40 40),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7657 u24 24),(R u65 Z19 65)⟩,⟨(R u79 Z768 79),Z4444,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1410,Z5433,Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R (R Z7201 u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R Z165 u12 12),Z3633,Z7761,(R Z165 u12 12)⟩,⟨Z989,Z4761,Z989,Z989⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5654,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2507 113),(R (R Z7373 u40 40) u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3856,Z297,Z297⟩,⟨Z1133,(R Z4943 u12 12),Z1133,Z1133⟩,⟨Z1789,Z6796,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R (R Z7465 u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,(R Z4104 u12 12),Z497,Z497⟩,⟨Z1304,Z5104,Z1304,Z1304⟩,⟨Z1975,(R Z6940 u80 80),Z1975,Z1975⟩,⟨(R Z3023 u60 60),(R Z7549 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7680 u24 24),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1445,Z5476,Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R Z7227 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3684,(R (R Z7797 u40 40) u108 108),Z187⟩,⟨Z1020,Z4814,Z1020,Z1020⟩,⟨Z1612,Z5718,Z1612,Z1612⟩,⟨(R u49 Z2524 49),(R Z7409 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3978,Z354,Z354⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z4970 u12 12),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1832,(R (R Z6822 u24 24) u108 108),Z1832,Z1832⟩,⟨(R u126 Z2778 126),(R (R Z7488 u64 64) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,⟨Z1330,Z5131,Z1330,Z1330⟩,⟨Z2083,(R (R Z6981 u24 24) u64 64),Z2083,Z2083⟩,⟨(R u124 Z3096 124),(R Z7576 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,Z7702,(R u65 Z68 65)⟩,⟨Z927,Z4572,Z927,Z927⟩,⟨(R u29 Z1468 29),Z5533,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7271 u40 40) u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z255,Z3738,Z7835,Z255⟩,⟨Z1036,Z4843,Z1036,Z1036⟩,⟨(R Z1657 u80 80),(R Z6369 u40 40),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2556 113),(R (R (R Z7427 u24 24) u80 80) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,Z4031,Z398,Z398⟩,⟨Z1197,(R Z5002 u12 12),Z1197,Z1197⟩,⟨Z1867,(R Z6847 u64 64),Z1867,Z1867⟩,⟨(R u49 Z2907 49),(R Z7509 u24 24),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4288,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1355,Z5316,Z1355,Z1355⟩,⟨Z2150,(R Z7069 u80 80),Z2150,Z2150⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7604 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7733 u40 40),(R u65 Z115 65)⟩,⟨Z962,(R Z4738 u12 12),Z962,Z962⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5598,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R (R Z2460 u40 40) u47 47) u64 64),Z7311,(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R (R Z2460 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨Z1101,(R Z4905 u12 12),Z1101,Z1101⟩,⟨Z1736,(R Z6760 u55 55),Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4075 u12 12),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1250 u120 120),Z5076,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1954,(R Z6867 u108 108),Z1954,Z1954⟩,⟨(R u126 Z2978 126),(R Z7531 u40 40),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨Z1383,Z5375,Z1383,Z1383⟩,⟨Z2191,(R Z7173 u80 80),Z2191,Z2191⟩,⟨Z3333,(R Z7640 u24 24),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R (R Z7661 u24 24) u40 40),(R u65 Z23 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4451,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1414,Z5438,Z1414,Z1414⟩,⟨Z2244,(R Z7208 u108 108),Z2244,Z2244⟩⟩,⟨⟨Z173,Z3641,(R (R Z7769 u40 40) u108 108),Z173⟩,⟨Z997,Z4787,Z997,Z997⟩,⟨(R u29 Z1555 29),Z5663,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z7390,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3868,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1139,(R Z4952 u12 12),Z1139,Z1139⟩,⟨(R Z1812 u103 103),(R Z6802 u55 55),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R (R (R Z7470 u55 55) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨Z1311,Z5109,Z1311,Z1311⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6944 u80 80),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u124 Z3034 124),(R Z7560 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R (R (R Z7684 u24 24) u55 55) u64 64),(R u1 Z40 1)⟩,⟨Z897,Z4528,Z897,Z897⟩,⟨(R u124 Z1449 124),Z5510,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),(R Z7232 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3716,(R (R Z7804 u40 40) u55 55),Z191⟩,⟨Z1024,Z4820,Z1024,Z1024⟩,⟨(R (R Z1630 u24 24) u64 64),Z5733,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7413 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3998,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1175,(R Z4979 u12 12),Z1175,Z1175⟩,⟨Z1845,(R (R Z6828 u24 24) u64 64),Z1845,Z1845⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7493 u40 40),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4168,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨(R u45 Z2095 45),(R Z7008 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7585,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3533,(R (R Z7711 u40 40) u64 64),Z87⟩,⟨Z931,Z4603,Z931,Z931⟩,⟨(R u29 Z1473 29),Z5544,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R Z7288 u55 55),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z262,Z3758,(R Z7848 u64 64),Z262⟩,⟨Z1040,Z4852,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6637 u55 55) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7431 u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4052 u12 12),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1228,(R Z5007 u12 12),Z1228,Z1228⟩,⟨Z1871,(R Z6852 u55 55),Z1871,Z1871⟩,⟨(R u113 Z2934 113),Z7513,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4296,Z593,Z593⟩,⟨Z1359,Z5330,Z1359,Z1359⟩,⟨Z2158,(R (R Z7074 u40 40) u80 80),Z2158,Z2158⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7615 u108 108),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R Z7740 u64 64),(R u65 Z125 65)⟩,⟨Z970,(R Z4742 u12 12),Z970,Z970⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7320 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z285,Z3826,Z285,Z285⟩,⟨Z1114,(R Z4909 u12 12),Z1114,Z1114⟩,⟨Z1751,(R Z6779 u80 80),Z1751,Z1751⟩,⟨Z2626,(R (R Z7449 u55 55) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z478,(R Z4084 u12 12),Z478,Z478⟩,⟨Z1254,Z5081,Z1254,Z1254⟩,⟨Z1961,(R Z6878 u55 55),Z1961,Z1961⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7537,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z693,Z4394,Z693,Z693⟩,⟨Z1388,Z5385,Z1388,Z1388⟩,⟨Z2203,(R Z7189 u80 80),Z2203,Z2203⟩,⟨Z3351,(R (R Z7644 u24 24) u40 40),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7667 u24 24) u108 108),(R u65 Z27 65)⟩,⟨Z793,Z4472,Z793,Z793⟩,⟨(R (R Z1437 u12 12) u60 60),Z5448,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7214 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩⟩,⟨⟨Z178,Z3647,(R Z7776 u108 108),Z178⟩,⟨Z1004,Z4799,Z1004,Z1004⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5675,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),(R Z7401 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1144,(R Z4957 u12 12),Z1144,Z1144⟩,⟨(R Z1817 u103 103),Z6808,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2746 56),(R (R Z7475 u55 55) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,⟨Z1321,Z5117,Z1321,Z1321⟩,⟨Z2067,Z6954,Z2067,Z2067⟩,⟨(R u124 Z3080 124),(R Z7567 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7688,(R u1 Z44 1)⟩,⟨Z907,Z4532,Z907,Z907⟩,⟨Z1453,Z5516,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R (R Z7237 u24 24) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,(R (R (R Z7814 u40 40) u55 55) u64 64),(R u1 Z195 1)⟩,⟨Z1028,Z4828,Z1028,Z1028⟩,⟨Z1641,Z5797,Z1641,Z1641⟩,⟨(R u49 Z2532 49),(R Z7417 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z382,Z4008,Z382,Z382⟩,⟨Z1181,(R Z4984 u12 12),Z1181,Z1181⟩,⟨Z1851,(R Z6835 u55 55),Z1851,Z1851⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7501 u24 24),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4254,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1345,Z5151,Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R Z7014 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z3202 126),(R Z7590 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R Z7719 u55 55),(R u1 Z91 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R u29 Z1478 29),Z5554,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2409 109),(R Z7294 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6716 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7435 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4063 u12 12),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1233,(R Z5022 u12 12),Z1233,Z1233⟩,⟨(R u109 Z1917 109),(R (R Z6856 u40 40) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7519,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4322,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1368,Z5353,Z1368,Z1368⟩,⟨Z2182,(R Z7087 u40 40),Z2182,Z2182⟩,⟨Z3318,(R Z7628 u55 55),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7747 u40 40) u64 64),(R u65 Z129 65)⟩,⟨Z980,Z4752,Z980,Z980⟩,⟨(R u93 Z1527 93),Z5612,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R Z7335 u24 24) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z289,Z3841,Z289,Z289⟩,⟨(R Z1119 u24 24),(R Z4914 u12 12),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1760,(R (R Z6785 u40 40) u80 80),Z1760,Z1760⟩,⟨(R Z2652 u60 60),(R (R Z7454 u80 80) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4094 u12 12),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1266 29),Z5090,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1966,(R Z6916 u64 64),Z1966,Z1966⟩,⟨(R u126 Z2989 126),(R Z7541 u40 40),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z714,Z4422,Z714,Z714⟩,⟨Z1396,Z5418,Z1396,Z1396⟩,⟨(R Z2215 u47 47),(R Z7193 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3357,(R (R Z7648 u24 24) u55 55),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38560 ok38560)
