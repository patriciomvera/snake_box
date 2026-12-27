import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s24461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264961092519480180776) (lf 57349) (lf 57349)) (node (lf 92919873962120) (lf 137998641790996) (lf 92919873962120) (lf 92919873962120)) (node (lf 14967054551) (lf 8560262105793049591822) (lf 14967054551) (lf 14967054551)) (lf 141304358953151)) (node (node (lf 110512261111941) (lf 7379517380278345973806) (lf 110512261111941) (lf 110512261111941)) (node (lf 12148170899) (lf 1130531060959739942) (lf 12148170899) (lf 12148170899)) (node (lf 1990885) (lf 1153055655092715542) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 131954281152576) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 1130538760896692312) (lf 2056347) (lf 2056347)) (node (lf 1080992018976014504) (lf 1098997064119550000) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 783718705078321192)) (node (node (lf 1351717) (lf 1130534357481406472) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1098953083654373384) (lf 48933703852101) (lf 48933703852101)) (lf 62129722695729) (lf 109961632350236))) (node (node (node (lf 1335443) (lf 963862685006069800) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 747682760361295894) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709622509769) (lf 972858889278455828) (lf 123709622509769) (lf 123709622509769)) (lf 1157564759124345056)) (node (node (lf 9887797121271134789642) (lf 123156980039726) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702322458773) (lf 138003205521456) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693605) (lf 7969876235535350530084) (lf 7315693605) (lf 7315693605)) (lf 3342673)) (node (node (lf 100615985488007) (lf 8265105227498765598796) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 1099009161364930670) (lf 4362592303) (lf 4362592303)) (node (lf 110016824881924623630630956) (lf 140750642348100) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 11544059948)) (node (node (lf 8412490009117514285188) (lf 137998104920076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 6051198665889813790732) (lf 128107668906181) (lf 128107668906181)) (lf 16577880275) (lf 138548935098396))) (node (node (node (lf 10000375941) (lf 95669054717996) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1130538756467507222) (lf 1433647) (lf 1433647)) (node (lf 794701) (lf 9076861015148939018260) (lf 794701) (lf 794701)) (lf 3326217)) (node (node (lf 1215988393071165446) (lf 1008905279020630068) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802505322663) (lf 1044942876092203076) (lf 135802505322663) (lf 135802505322663)) (node (lf 7449944167) (lf 91264834207782) (lf 7449944167) (lf 7449944167)) (lf 3244397)) (node (node (lf 172041) (lf 123159664394326) (lf 172041) (lf 172041)) (node (lf 12819226783) (lf 8781316786604770230280) (lf 12819226783) (lf 12819226783)) (node (lf 139104127393965) (lf 1062977062656868432) (lf 139104127393965) (lf 139104127393965)) (lf 1135012670153392192)) (node (node (lf 127005875314855) (lf 140754333827084) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 140746883989516) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 918828887621337132) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 1130533259848810532) (lf 35737416622125) (lf 35737416622125)) (node (lf 17114587295) (lf 1044917583901753366) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 1171593) (lf 1008906378532257846) (lf 1171593) (lf 1171593)) (node (lf 499755) (lf 138004547862608) (lf 499755) (lf 499755)) (node (lf 1908841) (lf 9076861025044543668262) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 14966579351) (lf 1130493675550572552) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 7969741112153366380552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114734831) (lf 9076861061328427384936) (lf 17114734831) (lf 17114734831)) (lf 756690504942682140)) (node (node (lf 7046766631) (lf 1130531059349127182) (lf 7046766631) (lf 7046766631)) (node (lf 1513262256791060552) (lf 738668407435853838) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2072827) (lf 94569274638376)))) (node (node (node (node (lf 548871) (lf 8265006128515753967656) (lf 548871) (lf 548871)) (node (lf 127554691580040) (lf 137998642053140) (lf 127554691580040) (lf 127554691580040)) (node (lf 16577650899) (lf 1153052356020912142) (lf 16577650899) (lf 16577650899)) (lf 9445881521099733975230)) (node (node (lf 1006739467) (lf 7527172397661583638574) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1130534359494672422) (lf 16308920467) (lf 16308920467)) (node (lf 1892515) (lf 747687703466000420) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 810733704834072708) (lf 8855355999663247949896) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 1130533264412213352) (lf 4094074925) (lf 4094074925)) (node (lf 15906726059) (lf 1099005860212703280) (lf 15906726059) (lf 15906726059)) (lf 918826688060915747)) (node (node (lf 88255274414894044026257412) (lf 1130538755527983112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 8781623031379431981064) (lf 48933166948361) (lf 48933166948361)) (lf 141303419363565) (lf 1080949679992766492))) (node (node (node (lf 1409359877) (lf 1134999473396285480) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 882790749182656534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15034163400) (lf 8560172037099036901396) (lf 15034163400) (lf 15034163400)) (lf 1157563658807279808)) (node (node (lf 11610988677) (lf 100067638165556) (lf 11610988677) (lf 11610988677)) (node (lf 1098977826827436180) (lf 138004547862576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15906709733) (lf 1062939679261327396) (lf 15906709733) (lf 15906709733)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 9298167931624653324364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 140754334679156) (lf 4228309023) (lf 4228309023)) (node (lf 132507057873101) (lf 9002983993249698086980) (lf 132507057873101) (lf 132507057873101)) (lf 918829992434565166)) (node (node (lf 30239724216359) (lf 137998105182220) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296242312) (lf 1153002877862707212) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 68727329415221) (lf 92369580261406))) (node (node (node (lf 13221666949) (lf 8855247897879028072492) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 1130494776941264932) (lf 25841409253391) (lf 25841409253391)) (node (lf 696349) (lf 738672805482364950) (lf 696349) (lf 696349)) (lf 3211535)) (node (node (lf 10671480971) (lf 1144013269855010868) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220161190) (lf 1071964473856475204) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7449927719) (lf 140748628820006) (lf 7449927719) (lf 7449927719)) (lf 3244399)) (node (node (lf 1286299) (lf 131956428636256) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 675614716265152520) (lf 1581121) (lf 1581121)) (node (lf 9298240007368015970476) (lf 1071986461069115472) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 688195)) (node (node (lf 8486285992611741450374) (lf 738675560569667598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129756131049612) (lf 1153029266142167052) (lf 129756131049612) (lf 129756131049612)) (lf 140204310421687) (lf 10603888670))) (node (node (node (lf 1171591) (lf 963864884029325356) (lf 1171591) (lf 1171591)) (node (lf 62126769446959) (lf 1107975678689460260) (lf 62126769446959) (lf 62126769446959)) (node (lf 17248821465) (lf 7969876227838769135638) (lf 17248821465) (lf 17248821465)) (lf 3227943)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 138005084799056) (lf 1548459) (lf 1548459)) (node (lf 13282128667113555558440) (lf 1044942872669356080) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408255)) (node (node (lf 1581215) (lf 137997836484616) (lf 1581215) (lf 1581215)) (node (lf 112163609419908) (lf 74772159791112) (lf 112163609419908) (lf 112163609419908)) (node (lf 17114718439) (lf 9076897092324469669996) (lf 17114718439) (lf 17114718439)) (lf 7379472334386467536924)) (node (node (lf 57727649128485) (lf 1130534357884059662) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396716473473078755400) (lf 8781388847497343172622) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2072701) (lf 7527055300772736909352)))) (node (node (node (node (lf 1106053) (lf 7896107275837910876200) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1130531059751780372) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061571222) (lf 1153003977911222292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304359002337)) (node (node (lf 13624254603) (lf 918829987132964910) (lf 13624254603) (lf 13624254603)) (node (lf 3557072917) (lf 1130538757541249062) (lf 3557072917) (lf 3557072917)) (node (lf 1089999768121016482) (lf 1153012775078117412) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195205)) (node (node (lf 3691241495) (lf 123158724870216) (lf 3691241495) (lf 3691241495)) (node (lf 16980123837) (lf 1130538761970434152) (lf 16980123837) (lf 16980123837)) (node (lf 1941613) (lf 140753326932016) (lf 1941613) (lf 1941613)) (lf 11275624488)) (node (node (lf 99517145063557) (lf 698139315498287116) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 1153049057083326472) (lf 57729796874249) (lf 57729796874249)) (lf 140753663541484) (lf 8265105201110486532124))) (node (node (node (lf 4630618117) (lf 117659019165736) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 1130522263792844822) (lf 130304812884133) (lf 130304812884133)) (node (lf 1826971) (lf 1044916484390387732) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 13758734477) (lf 105565196386356) (lf 13758734477) (lf 13758734477)) (node (lf 3691405335) (lf 135250333057072) (lf 3691405335) (lf 3691405335)) (node (lf 16443613413) (lf 140748494864420) (lf 16443613413) (lf 16443613413)) (lf 3342691)) (node (node (lf 963870386419851398) (lf 139651667968076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341855) (lf 7969624018563054534664) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091621) (lf 1153051260133146692) (lf 139104396091621) (lf 139104396091621)) (lf 819754099167117364)) (node (node (lf 88859811120685952419553314) (lf 1130531059214909452) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1925323) (lf 738667307924226060) (lf 1925323) (lf 1925323)) (lf 13724936101521842143284) (lf 810734799982854174))) (node (node (node (lf 1006706695) (lf 100067101294636) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 1130511269615927332) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101321431) (lf 8781388851895389683734) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 1171591) (lf 131953475846196) (lf 1171591) (lf 1171591)) (node (lf 9076653868811560468630) (lf 1107993270875504708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908967) (lf 972868784883367974) (lf 1908967) (lf 1908967)) (lf 3277173)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 7231862342004387381256) (lf 17248559293) (lf 17248559293)) (node (lf 69826572574823) (lf 140753863868496) (lf 69826572574823) (lf 69826572574823)) (lf 17046986878)) (node (node (lf 26940786663461) (lf 137998239137806) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663119) (lf 1098955282677628940) (lf 1663119) (lf 1663119)) (lf 140204310192311) (lf 9371954882630858309662))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 137999849750566) (lf 62126769446953) (lf 62126769446953)) (node (lf 942181) (lf 1044917583902015510) (lf 942181) (lf 942181)) (lf 3375405)) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 17181925456) (lf 1564843) (lf 1564843)) (node (lf 132506789388457) (lf 127550328799280) (lf 132506789388457) (lf 132506789388457)) (lf 774708756574732316)) (node (node (lf 1843393) (lf 137997836746760) (lf 1843393) (lf 1843393)) (node (lf 1761481) (lf 882780299124572168) (lf 1761481) (lf 1761481)) (lf 1974385) (lf 7084360458003596869660)) (node (node (lf 3288670217) (lf 140747891392526) (lf 3288670217) (lf 3288670217)) (node (lf 133055269986450) (lf 1153012773601722382) (lf 133055269986450) (lf 133055269986450)) (lf 1153060609606975724) (lf 6715425583125804515368)))) (node (node (node (node (lf 1204359) (lf 918826688598081576) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 1130537656821645332) (lf 15772016811) (lf 15772016811)) (node (lf 5973401673) (lf 7231871355800711905300) (lf 5973401673) (lf 5973401673)) (lf 141304224686305)) (node (node (lf 42334217805837) (lf 112161863598126) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 138001863180336) (lf 99517816152213) (lf 99517816152213)) (node (lf 7047258181) (lf 1044925280483147812) (lf 7047258181) (lf 7047258181)) (lf 3178833)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 1130534364192292972) (lf 12684992669) (lf 12684992669)) (node (lf 68727060930605) (lf 972885277557784644) (lf 68727060930605) (lf 68727060930605)) (lf 900814494413422636)) (node (node (lf 125906229502117) (lf 1130493675819008012) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 1153055654153191432) (lf 13490495625) (lf 13490495625)) (lf 7986913395) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 1130533258909286422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056395) (lf 8781623037976501747732) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 7527046286980775231620) (lf 8855355988668131672116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 107762542051396) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443547813) (lf 8707908128071660404772) (lf 16443547813) (lf 16443547813)) (lf 3260777)) (node (node (lf 5972877333) (lf 16107044948) (lf 5972877333) (lf 5972877333)) (node (lf 17114341567) (lf 666607514862911496) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 1071975465952673872) (lf 139104396091565) (lf 139104396091565)) (lf 900819991971561526)) (node (node (lf 100617059377319) (lf 1130534357749841932) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 8560027917512914272268) (lf 44535388872717) (lf 44535388872717)) (lf 1135041812513980596) (lf 100066161770526))) (node (node (node (lf 2617368583) (lf 900814489111822380) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1130522264732368932) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 17114587351) (lf 7231871356900223533078) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 11745222795) (lf 8265006136212335362102) (lf 11745222795) (lf 11745222795)) (node (lf 532533) (lf 138003205521488) (lf 532533) (lf 532533)) (node (lf 16040911015) (lf 8560262118987189125158) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 157234323775510) (lf 698136016694919176) (lf 157234323775510) (lf 157234323775510)) (node (lf 46734412161093) (lf 1153011673687425032) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584177088541573166) (lf 9076861052532334362712) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 8855148809891132719132)) (node (node (lf 3288670247) (lf 137998239399950) (lf 3288670247) (lf 3288670247)) (node (lf 130856783528078) (lf 9076861010750892507148) (lf 130856783528078) (lf 130856783528078)) (lf 1144050111280234678) (lf 7379472340983537303592))) (node (node (node (lf 11342520455) (lf 131952938975276) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 137999850012710) (lf 1466419) (lf 1466419)) (node (lf 942115) (lf 8781695096670051434518) (lf 942115) (lf 942115)) (lf 3211569)) (node (node (lf 5704687637) (lf 1135012667535818816) (lf 5704687637) (lf 5704687637)) (node (lf 1466523) (lf 1130533263338471512) (lf 1466523) (lf 1466523)) (node (lf 1080992019110461608) (lf 17180524592) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 10469531676)) (node (node (lf 1351843) (lf 1130531058946473992) (lf 1351843) (lf 1351843)) (node (lf 1892567) (lf 1153029265873731592) (lf 1892567) (lf 1892567)) (lf 62129856913489) (lf 100066027552796)) (node (node (lf 92919941079177) (lf 1130493676355878932) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 7969876223440722624526) (lf 1761367) (lf 1761367)) (lf 2089087) (lf 98967321215016))))) (node (node (node (node (node (lf 90117) (lf 100066832859176) (lf 90117) (lf 90117)) (node (lf 127554691580068) (lf 882790749048438804) (lf 127554691580068) (lf 127554691580068)) (node (lf 16577667287) (lf 8781623034677966864398) (lf 16577667287) (lf 16577667287)) (lf 141304358887615)) (node (node (lf 13490266249) (lf 7527091332868290822190) (lf 13490266249) (lf 13490266249)) (node (lf 16308936883) (lf 1062940781927301158) (lf 16308936883) (lf 16308936883)) (node (lf 1876131) (lf 1153056754604359702) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 85771907383428) (lf 138551351017536) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150015983770) (lf 140751985139800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449976939) (lf 140751984590896) (lf 7449976939) (lf 7449976939)) (lf 810740302842593320)) (node (node (lf 88253503491431971867082756) (lf 1098963530357309448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 140746615816200) (lf 57729796874309) (lf 57729796874309)) (lf 62129722499121) (lf 112160655638556))) (node (node (node (lf 729663413244969092) (lf 1008898681950863400) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416781) (lf 1130494776001740822) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034163414) (lf 140747420860436) (lf 15034163414) (lf 15034163414)) (lf 1157564759124345024)) (node (node (lf 9887797121271134789636) (lf 131953073193006) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 846776247694688404) (lf 127553751547952) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7852564549) (lf 8560172045895129923620) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 118208171532423) (lf 117661435084876) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 1130537662861443182) (lf 4362592287) (lf 4362592287)) (node (lf 110016382146554406048989228) (lf 8560262135479863541828) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 819750800632234030)) (node (node (lf 8412526037914533249156) (lf 882790748511567884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 7231790286609372577804) (lf 119310502109321) (lf 119310502109321)) (lf 16577880243) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 7379508371979579588652) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 140747891458070) (lf 26941189316623) (lf 26941189316623)) (node (lf 1024097) (lf 1153051256911921172) (lf 1024097) (lf 1024097)) (lf 3195149)) (node (node (lf 1215997189164187654) (lf 1080962874132299828) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802505322647) (lf 1130531062973005892) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986815079) (lf 972868784883105830) (lf 7986815079) (lf 7986815079)) (lf 3309933)) (node (node (lf 5972860937) (lf 9371954913417183887446) (lf 5972860937) (lf 5972860937)) (node (lf 17114325167) (lf 1153002877594271752) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368016167116) (lf 1071984262045827152) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1080973872671359048)) (node (node (lf 127004935774343) (lf 698139315632504846) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886822541) (lf 882782498147827724) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351) (lf 8265060166213724373022))) (node (node (node (lf 1122439) (lf 8265060173910305767468) (lf 1122439) (lf 1122439)) (node (lf 62125695688749) (lf 1071946881670430756) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843297) (lf 1071939182068629526) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 1155209) (lf 12214501430) (lf 1155209) (lf 1155209)) (node (lf 1414164371881738282) (lf 130852286480464) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 13282160193960349040712) (lf 1153052357631524902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3416479)) (node (node (lf 12819095695) (lf 747682759421771784) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943859833552900) (lf 8560036922513145774088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194287) (lf 1153051262549065832) (lf 16175194287) (lf 16175194287)) (lf 92369446043676)) (node (node (lf 57727112241161) (lf 1062934733740933134) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271052884082760) (lf 7231862345302922264590) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2089211) (lf 6641611585233067819048)))) (node (node (node (node (lf 155659) (lf 8855301938875533361192) (lf 155659) (lf 155659)) (node (lf 127554691563656) (lf 972862741596012564) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430134423) (lf 675621311187435540) (lf 14430134423) (lf 14430134423)) (lf 9445881521099197104318)) (node (node (lf 2885804043) (lf 900815588623450158) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 1098969578946330662) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 7969741127546529169444) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 98966516703364) (lf 112163608428616) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953559221) (lf 1071984265065775208) (lf 12953559221) (lf 12953559221)) (node (lf 16040943819) (lf 140753058463792) (lf 16040943819) (lf 16040943819)) (lf 918826693899681832)) (node (node (lf 99517413531813) (lf 140747891343368) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 9002983960264349253640) (lf 57729259970569) (lf 57729259970569)) (lf 141303419363561) (lf 10469670940))) (node (node (node (lf 2483101701) (lf 1144006672785244200) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 1130511268676403222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1827027) (lf 9076680871163843870740) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 13758472325) (lf 9297978767246163886132) (lf 13758472325) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 130852286480432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443580645) (lf 1071946878650286116) (lf 16443580645) (lf 16443580645)) (lf 3162467)) (node (node (lf 963857191810515078) (lf 9371954907919625748556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341879) (lf 140754334695542) (lf 8523341879) (lf 8523341879)) (node (lf 132507057873069) (lf 1153040265016705092) (lf 132507057873069) (lf 132507057873069)) (lf 95668451049518)) (node (node (lf 30239321546759) (lf 972862741059141644) (lf 30239321546759) (lf 30239321546759)) (node (lf 1679563) (lf 6051207673089068548108) (lf 1679563) (lf 1679563)) (lf 68727329169461) (lf 7379472335485979164702))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 90170355744804) (lf 34637770711055) (lf 34637770711055)) (node (lf 1024077) (lf 7231862349700968775702) (lf 1024077) (lf 1024077)) (lf 3244303)) (node (node (lf 11745222795) (lf 8265105214304626065460) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161174) (lf 1130534361507938372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7986798631) (lf 882796791798988838) (lf 7986798631) (lf 7986798631)) (lf 3285391)) (node (node (lf 1302683) (lf 9298240000213807661152) (lf 1302683) (lf 1302683)) (node (lf 4362592305) (lf 7969669054559328321544) (lf 4362592305) (lf 4362592305)) (node (lf 9298226494919463764140) (lf 1099008059235991632) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 15033720928)) (node (node (lf 8486322021408760414342) (lf 747682759824424974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062962225558880396) (lf 972854491232206860) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 135805995245751) (lf 8265105202209998159902))) (node (node (node (lf 11208417415) (lf 1080958476085788716) (lf 11208417415) (lf 11208417415)) (node (lf 35737416605737) (lf 140748495478820) (lf 35737416605737) (lf 35737416605737)) (node (lf 140752589668568) (lf 8560172038198548529174) (lf 140752589668568) (lf 140752589668568)) (lf 3260711)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 135250333057104) (lf 1548443) (lf 1548443)) (node (lf 13282160193960348811304) (lf 1071964470836232240) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473791)) (node (node (lf 1843359) (lf 882790748243132424) (lf 1843359) (lf 1843359)) (node (lf 1026932878649892996) (lf 972852292208689160) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911023) (lf 1153056760375722092) (lf 16040911023) (lf 16040911023)) (lf 7527046286976412385308)) (node (node (lf 2751766537) (lf 1130537656418992142) (lf 2751766537) (lf 2751766537)) (node (lf 16309215443) (lf 9002749776382260445198) (lf 16309215443) (lf 16309215443)) (lf 141304224719085) (lf 7895990182247599030312)))) (node (node (node (node (lf 1138821) (lf 8855337967672552390696) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1062934734143586324) (lf 11611234443) (lf 11611234443)) (node (lf 1777753) (lf 7231862348601457147924) (lf 1777753) (lf 1777753)) (lf 141304359002305)) (node (node (lf 11476787339) (lf 7896125293534955274286) (lf 11476787339) (lf 11476787339)) (node (lf 7852171301) (lf 140748629696550) (lf 7852171301) (lf 7852171301)) (node (lf 1876069) (lf 882795691481890852) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 5838725143) (lf 9371954905720602493000) (lf 5838725143) (lf 5838725143)) (node (lf 12685058221) (lf 140753058881640) (lf 12685058221) (lf 12685058221)) (node (lf 68726792478797) (lf 1099009158747635760) (lf 68726792478797) (lf 68726792478797)) (lf 783720904101576748)) (node (node (lf 125906229469349) (lf 1130484879725854732) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745161) (lf 9076861008551869251592) (lf 57730333745161) (lf 57730333745161)) (lf 140753663541480) (lf 117658213859356))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1044920335768289302) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728715) (lf 1062930883168305172) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 95118293049477) (lf 900818887158333492) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691307031) (lf 138005219033136) (lf 3691307031) (lf 3691307031)) (node (lf 15906676933) (lf 8560262117887677497380) (lf 15906676933) (lf 15906676933)) (lf 3178857)) (node (node (lf 7896026205551422750854) (lf 14362001492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 7969633025762309292040) (lf 12953575607) (lf 12953575607)) (node (lf 132507057823949) (lf 1153055658179723332) (lf 132507057823949) (lf 132507057823949)) (lf 864790095440904244)) (node (node (lf 88859811084653856798556166) (lf 1062934733606715404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663115) (lf 7231862344203410636812) (lf 1663115) (lf 1663115)) (lf 139104664576181) (lf 98966650126366))) (node (node (node (lf 1543577607) (lf 8265006130714777223212) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 90170356006948) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843423) (lf 9002749780780306956310) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 11745353871) (lf 9298239976024551850036) (lf 11745353871) (lf 11745353871)) (node (lf 450613) (lf 1130538759554515012) (lf 450613) (lf 450613)) (node (lf 15638257831) (lf 1044926379995037734) (lf 15638257831) (lf 15638257831)) (lf 3309941)) (node (node (lf 10537312397) (lf 139654889193596) (lf 10537312397) (lf 10537312397)) (node (lf 140750441922748) (lf 738665111048454152) (lf 140750441922748) (lf 140750441922748)) (node (lf 69826572574767) (lf 8707908156658962727000) (lf 69826572574767) (lf 69826572574767)) (lf 6198817663272125448220)) (node (node (lf 2751782949) (lf 882790748645785614) (lf 2751782949) (lf 2751782949)) (node (lf 1958111) (lf 8560262104693537964044) (lf 1958111) (lf 1958111)) (lf 135805189939383) (lf 139648580960286))) (node (node (node (lf 4899020807) (lf 8855446056262632734764) (lf 4899020807) (lf 4899020807)) (node (lf 11216124826914795126824) (lf 882796796832153638) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 876647) (lf 1062931982679932950) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 7748434236364146507923) (lf 963875879145603136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 1044953871208480856) (lf 1564827) (lf 1564827)) (node (lf 128108474212521) (lf 129749620490288) (lf 128108474212521) (lf 128108474212521)) (lf 783715955829489692)) (node (node (lf 123158188507292) (lf 972862740790706184) (lf 123158188507292) (lf 123158188507292)) (node (lf 1892553) (lf 7969876220142187741192) (lf 1892553) (lf 1892553)) (lf 62129856946281) (lf 8264952078723155656732)) (node (node (lf 7046832169) (lf 140754333843470) (lf 7046832169) (lf 7046832169)) (node (lf 64327403610181) (lf 972855590743572494) (lf 64327403610181) (lf 64327403610181)) (lf 1153060609606975676) (lf 7379508369780556333096)))) (node (node (node (node (lf 1335431) (lf 8855355982071061905448) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 140754333892628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510288981) (lf 747678907372978196) (lf 6510288981) (lf 6510288981)) (lf 141304224686273)) (node (node (lf 9887652997285959254020) (lf 1080959575597416494) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573477) (lf 10402529328) (lf 134702322573477) (lf 134702322573477)) (node (lf 7047258149) (lf 1071946878650023972) (lf 7047258149) (lf 7047258149)) (lf 3211601)) (node (node (lf 100615985488019) (lf 1080976068271833164) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 1130537662727225452) (lf 16980091053) (lf 16980091053)) (node (lf 62129722466349) (lf 1044942872669454404) (lf 62129722466349) (lf 62129722466349)) (lf 918828892922937388)) (node (node (lf 125905692565637) (lf 747682759690207244) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143177) (lf 1153056753664835592) (lf 15638143177) (lf 15638143177)) (lf 16577896691) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 6641611587432091074604) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 1071941933532561430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663131) (lf 9002983966861419020308) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 138001863278660) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369543845) (lf 8781695104366632828964) (lf 15369543845) (lf 15369543845)) (lf 3309929)) (node (node (lf 188425) (lf 16912449620) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 7231790284410349322248) (lf 12819292335) (lf 12819292335)) (node (lf 132507057627309) (lf 1098997064119550032) (lf 132507057627309) (lf 132507057627309)) (lf 12215148598)) (node (node (lf 96218610196615) (lf 1098963530625744908) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162573) (lf 1153011673955860492) (lf 59928820162573) (lf 59928820162573)) (lf 138554908754100) (lf 864777995511398430))) (node (node (node (lf 2617434119) (lf 8855337969871575646252) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260750) (lf 1044925283906158628) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14967038111) (lf 747680006884605974) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 11745353871) (lf 105565330604086) (lf 11745353871) (lf 11745353871)) (node (lf 434217) (lf 127553751547984) (lf 434217) (lf 434217)) (node (lf 2023655) (lf 8781623047872106397734) (lf 2023655) (lf 2023655)) (lf 3277175)) (node (node (lf 157234323775502) (lf 698139315229851656) (lf 157234323775502) (lf 157234323775502)) (node (lf 97926681115943860034904130) (lf 747672308155727880) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13503584177088541540398) (lf 1153051261475323992) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 86871887822876)) (node (node (lf 26940786663433) (lf 972862741193359374) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 6051207674188580175886) (lf 62127843418185) (lf 62127843418185)) (lf 1112522164304265398) (lf 7527046293573482151976))) (node (node (node (lf 13490004103) (lf 138550008840236) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 972868789379727398) (lf 3691421747) (lf 3691421747)) (node (lf 106994141370981130044981282) (lf 1153049058022850582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337)) (node (node (lf 46732801187861) (lf 1144019866924777536) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056371) (lf 1071975468972752984) (lf 2056371) (lf 2056371)) (node (lf 8855486620552901755048) (lf 1044953867785797680) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 10940039198)) (node (node (lf 1368227) (lf 1062934733338279944) (lf 1368227) (lf 1368227)) (node (lf 1761415) (lf 972852292208951304) (lf 1761415) (lf 1761415)) (lf 62129856913457) (lf 864776895999770652)) (node (node (lf 128104447402149) (lf 747682760227078164) (lf 128104447402149) (lf 128104447402149)) (node (lf 65426915254295) (lf 8560172033800502018062) (lf 65426915254295) (lf 65426915254295)) (lf 210015244697662) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 286725) (lf 9297978760649094119464) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 1130511268542185492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564384919) (lf 1153040261392826382) (lf 14564384919) (lf 14564384919)) (lf 9445881521099734106334)) (node (node (lf 900812293645844612) (lf 7896026214343152943150) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388627) (lf 1130533259983028262) (lf 12282388627) (lf 12282388627)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (lf 3473723)) (node (node (lf 98966516703378) (lf 139650862661696) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362575917) (lf 140754334449752) (lf 4362575917) (lf 4362575917)) (node (lf 16040960235) (lf 1062977062656868400) (lf 16040960235) (lf 16040960235)) (lf 864783498371137576)) (node (node (lf 88255274378863047984037892) (lf 1130537656016338952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8560262102494514708488) (lf 44535120437257) (lf 44535120437257)) (lf 62129454063665) (lf 963856087936303132))) (node (node (node (lf 1089541) (lf 1080956277062533160) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 85222217875478) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564376776) (lf 882786896194338836) (lf 14564376776) (lf 14564376776)) (lf 9482770506746634698944)) (node (node (lf 11610988683) (lf 138550143057966) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675319574692) (lf 138004279394352) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7852564517) (lf 972867685371740196) (lf 7852564517) (lf 7852564517)) (lf 3539287)) (node (node (lf 118209782210711) (lf 8855446073854818779212) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 1130538762373087342) (lf 8523358271) (lf 8523358271)) (node (lf 110016824881924623227781164) (lf 8707836088069808390212) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 864786796906020910)) (node (node (lf 8412526040113556504708) (lf 1130511268005314572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 666609716033650700) (lf 128106595131529) (lf 128106595131529)) (lf 9224480056519836713138) (lf 7379454321087469649950))) (node (node (node (lf 13221601413) (lf 7527082324569524437036) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 140754333909014) (lf 61026184060967) (lf 61026184060967)) (node (lf 794653) (lf 1153055654958497812) (lf 794653) (lf 794653)) (lf 3244301)) (node (node (lf 1215997190170861578) (lf 12080283700) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 135801968320663) (lf 1062957274601717828) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 1044926379994775590) (lf 7047274535) (lf 7047274535)) (lf 3342701)) (node (node (lf 729109) (lf 131955757547606) (lf 729109) (lf 729109)) (node (lf 17114325151) (lf 675614714117668872) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007368016167084) (lf 1108013059601662032) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13423108168)) (node (node (lf 100617059360903) (lf 698140415144149006) (lf 100617059360903) (lf 100617059360903)) (node (lf 129756131049668) (lf 7969876222341210996748) (lf 129756131049668) (lf 129756131049668)) (lf 13798700558169410289718) (lf 112160789856286))) (node (node (node (lf 10134610055) (lf 8855355984270085161004) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 1130534359360454692) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101321433) (lf 140747555078166) (lf 15101321433) (lf 15101321433)) (lf 3162407)) (node (node (lf 9530605704) (lf 8265105215404137693238) (lf 9530605704) (lf 9530605704)) (node (lf 1564861) (lf 138004682096720) (lf 1564861) (lf 1564861)) (node (lf 13282160193960349040680) (lf 107757508788272) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359103)) (node (node (lf 8191210140077751713934) (lf 1130494775062216712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1153012773199069192) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114718443) (lf 1153052362060709992) (lf 17114718443) (lf 17114718443)) (lf 6420241642551826022428)) (node (node (lf 3288670245) (lf 1130533258372415502) (lf 3288670245) (lf 3288670245)) (node (lf 1513271053890756684) (lf 738668409583337486) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 2056435) (lf 6715398561528040243240)))) (node (node (node (node (lf 286731) (lf 105564391079976) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1130522263658627092) (lf 1400875) (lf 1400875)) (node (lf 14967038103) (lf 7231799298206673846292) (lf 14967038103) (lf 14967038103)) (lf 9408965512754617893054)) (node (node (lf 9597722763) (lf 8265042160611307880494) (lf 9597722763) (lf 9597722763)) (node (lf 3557187621) (lf 1130537658029604902) (lf 3557187621) (lf 3557187621)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 1237015) (lf 9298077857433082495048) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1130534363923857512) (lf 12953559213) (lf 12953559213)) (node (lf 16040943787) (lf 1071986461069115440) (lf 16040943787) (lf 16040943787)) (lf 1080956277062172707)) (node (node (lf 95119098552453) (lf 140754333794312) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333810761) (lf 9076770936559321677832) (lf 57730333810761) (lf 57730333810761)) (lf 141303419347177) (lf 1134992876326518812))) (node (node (node (lf 4630585349) (lf 8265105207707556298792) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 85222218137622) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827019) (lf 1153029266679037972) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 11611119757) (lf 864790090139303988) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675319459988) (lf 138004682096688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15638241477) (lf 1098968476817162276) (lf 15638241477) (lf 15638241477)) (lf 3195235)) (node (node (lf 963870386419851410) (lf 131955086458956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 5460866824533992112136) (lf 4228243487) (lf 4228243487)) (node (lf 139104127639757) (lf 1153049061109858372) (lf 139104127639757) (lf 139104127639757)) (lf 1080959579020197934)) (node (node (lf 30239724199943) (lf 1130522263121756172) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772262603) (lf 1153003977374351372) (lf 15772262603) (lf 15772262603)) (lf 13724936101522781667380) (lf 7527046288075924013086))) (node (node (node (lf 7231862348606289805445) (lf 9297969755648862617644) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 137999715532836) (lf 61026049777679) (lf 61026049777679)) (node (lf 630813) (lf 738672807629848598) (lf 630813) (lf 630813)) (lf 3260687)) (node (node (lf 1171595) (lf 117659824472116) (lf 1171595) (lf 1171595)) (node (lf 1107986125593821334) (lf 1098986071620747332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16040927463) (lf 7969876236634862157862) (lf 16040927463) (lf 16040927463)) (lf 3342703)) (node (node (lf 1269907) (lf 138553498501216) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 1153003977105915912) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9298240007367613317292) (lf 1108015258624950352) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 15033172035)) (node (node (lf 8486322024707295297670) (lf 1130494775464869902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131000460) (lf 1044912086343876620) (lf 129756131000460) (lf 129756131000460)) (lf 140204310323415) (lf 117658348077086))) (node (node (node (lf 1237127) (lf 11543412780) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 140754334023716) (lf 62125695672361) (lf 62125695672361)) (node (lf 843877) (lf 1153029266813255702) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 138005219033168) (lf 2056381) (lf 2056381)) (node (lf 13282160193960214593576) (lf 140750642249776) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506559)) (node (node (lf 1581213) (lf 1130511267736879112) (lf 1581213) (lf 1581213)) (node (lf 125357748953220) (lf 1044909887320358920) (lf 125357748953220) (lf 125357748953220)) (lf 17114718383) (lf 94568469331996)) (node (node (lf 7046766629) (lf 1107970730014720014) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 9076536752677232869390) (lf 14430134419) (lf 14430134419)) (lf 141304224719037) (lf 95668786282536)))) (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1130533258775068692) (lf 15772000427) (lf 15772000427)) (node (lf 5973401685) (lf 738671708118220820) (lf 5973401685) (lf 5973401685)) (lf 141304358904033)) (node (node (lf 7453250302387237781643) (lf 8265060175009817395246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 140754334040102) (lf 7852171285) (lf 7852171285)) (node (lf 7315726437) (lf 90165322580004) (lf 7315726437) (lf 7315726437)) (lf 3293509)) (node (node (lf 5838921751) (lf 131954818023496) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 140754334580840) (lf 12685058205) (lf 12685058205)) (node (lf 68726792478765) (lf 140753461166128) (lf 68726792478765) (lf 68726792478765)) (lf 810742495423397932)) (node (node (lf 125905424130181) (lf 698140415009931276) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564270277) (lf 1153051256106614792) (lf 14564270277) (lf 14564270277)) (lf 140753663525096) (lf 9298122869240100470812))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 1130531059885998102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2056403) (lf 1107966880113098772) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 112711552835717) (lf 109963242962996) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 17181138992) (lf 7986405415) (lf 7986405415)) (node (lf 15906676901) (lf 8707836070477622345764) (lf 15906676901) (lf 15906676901)) (lf 3211625)) (node (node (lf 1543675913) (lf 1144031961552699476) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 1152999579059339272) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 1044953867785797712) (lf 132507057823917) (lf 132507057823917)) (lf 12080930868)) (node (node (lf 88859811120682653817520134) (lf 1130533258238197772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 738667310071709708) (lf 1679437) (lf 1679437)) (lf 139104664461493) (lf 7084369466302363254814))) (node (node (node (lf 2617319431) (lf 105564659515436) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 137999715794980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 17114603743) (lf 9076536757075279380502) (lf 17114603743) (lf 17114603743)) (lf 3490079)) (node (node (lf 1302671) (lf 138550545711156) (lf 1302671) (lf 1302671)) (node (lf 532535) (lf 140750642962500) (lf 532535) (lf 532535)) (node (lf 16577847527) (lf 1062940778772955174) (lf 16577847527) (lf 16577847527)) (lf 3162487)) (node (node (lf 846763051944411276) (lf 698134917183275016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 7969732104954111623176) (lf 565315) (lf 565315)) (node (lf 69826438291503) (lf 8781695132953935151192) (lf 69826438291503) (lf 69826438291503)) (lf 711654508668895260)) (node (node (lf 22542605918217) (lf 1130511268139532302) (lf 22542605918217) (lf 22542605918217)) (node (lf 1826959) (lf 8707836057283482812428) (lf 1826959) (lf 1826959)) (lf 1144050111280365782) (lf 6420241649148895789096))) (node (node (node (lf 4899020805) (lf 123156845821996) (lf 4899020805) (lf 4899020805)) (node (lf 11216124835161333678120) (lf 1130511269750145062) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 843843) (lf 140747555340310) (lf 843843) (lf 843843)) (lf 3457327)) (node (node (lf 3557007381) (lf 1080969471202066496) (lf 3557007381) (lf 3557007381)) (node (lf 2056383) (lf 1130531064315183192) (lf 2056383) (lf 2056383)) (node (lf 132506789159081) (lf 130849266335792) (lf 132506789159081) (lf 132506789159081)) (lf 864780749122306076)) (node (node (lf 303139) (lf 1130522262853320712) (lf 303139) (lf 303139)) (node (lf 1646727) (lf 8560172030501967134728) (lf 1646727) (lf 1646727)) (lf 62129856946257) (lf 98966515908636)) (node (node (lf 57727649128457) (lf 698140415546802196) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972254741) (lf 140747018207246) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606910140) (lf 810740297540993064)))) (node (node (node (node (lf 1204363) (lf 112161460944936) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 738675561106538518) (lf 1417261) (lf 1417261)) (node (lf 5973385289) (lf 882786895388868628) (lf 5973385289) (lf 5973385289)) (lf 141304224555201)) (node (node (lf 9887797112474035109892) (lf 11677630510) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322573461) (lf 16844980272) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852630117) (lf 140748494602276) (lf 7852630117) (lf 7852630117)) (lf 3244369)) (node (node (lf 118208171532435) (lf 13690896460) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091037) (lf 1108015261108060268) (lf 16980091037) (lf 16980091037)) (node (lf 68726792233005) (lf 1062957271447371844) (lf 68726792233005) (lf 68726792233005)) (lf 94568939421740)) (node (node (lf 6641602578041397330052) (lf 1130494775330652172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270217) (lf 6051171644292049518604) (lf 14564270217) (lf 14564270217)) (lf 16443662547) (lf 9298239962830412316700))) (node (node (node (lf 11074084997) (lf 7379481350381815316524) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1130534358420930582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1126021966727823514) (lf 1153040261795479572) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3227913)) (node (node (lf 25840603750411) (lf 9298077846437966217268) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418983) (lf 972885282054144068) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003074085041038983332) (lf 1153049058962374692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342697)) (node (node (lf 5972877321) (lf 17046683732) (lf 5972877321) (lf 5972877321)) (node (lf 12819292319) (lf 666607517010395144) (lf 12819292319) (lf 12819292319)) (node (lf 139104127590605) (lf 1108004263508508752) (lf 139104127590605) (lf 139104127590605)) (lf 1080969474624847936)) (node (node (lf 127005338443943) (lf 1130537656284774412) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551661581) (lf 76971183046668) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615604) (lf 7896071241543333707806))) (node (node (node (lf 9597689991) (lf 109962706092076) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1130531060825522212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2089183) (lf 82468741185558) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 9597722761) (lf 109963377180726) (lf 9597722761) (lf 9597722761)) (node (lf 532521) (lf 138004279394384) (lf 532521) (lf 532521)) (node (lf 16577781927) (lf 1153040263003439142) (lf 16577781927) (lf 16577781927)) (lf 3342711)) (node (node (lf 10671546511) (lf 698140414741495816) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 7231871349203642138632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203907735787) (lf 1153056759033544792) (lf 140203907735787) (lf 140203907735787)) (lf 9297870667660967264284)) (node (node (lf 57727649128487) (lf 1130522263255973902) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 1153003977508569102) (lf 62128917192777) (lf 62128917192777)) (lf 1144050110474928310) (lf 774711500521963560))) (node (node (node (lf 11342520453) (lf 139649520484396) (lf 11342520453) (lf 11342520453)) (node (lf 92487031301390908245950482) (lf 1130522264866586662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581)) (lf 3195187)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 1130534362850115672) (lf 1400987) (lf 1400987)) (node (lf 1049465172316979368) (lf 1062968266563715120) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 774711497837576227)) (node (node (lf 1400995) (lf 1130533257969762312) (lf 1400995) (lf 1400995)) (node (lf 126458200129670) (lf 1044909887320621064) (lf 126458200129670) (lf 126458200129670)) (lf 62129856716849) (lf 105563585773596)) (node (node (lf 128104447402121) (lf 1130494775867523092) (lf 128104447402121) (lf 128104447402121)) (node (lf 188022394642454) (lf 972855590743834638) (lf 188022394642454) (lf 188022394642454)) (lf 210015244632126) (lf 819747496795750440))))) (node (node (node (node (node (lf 90119) (lf 7379562412976084877352) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 85222083919892) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804250415255) (lf 9076861011850404134926) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099734106302)) (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 1071947981182058534) (lf 16308953267) (lf 16308953267)) (node (lf 1990887) (lf 7231871364596804927524) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 98966046916740) (lf 918844280784126024) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575901) (lf 1062977065811017832) (lf 4362575901) (lf 4362575901)) (node (lf 15906726091) (lf 1071984262045827120) (lf 15906726091) (lf 15906726091)) (lf 900812295390167080)) (node (node (lf 88255274414891845003001860) (lf 1107970729612066824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 8707836055084459556872) (lf 57730333745221) (lf 57730333745221)) (lf 132507192107241) (lf 1008892084881096732))) (node (node (node (lf 872488965) (lf 11274977320) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 137998776008726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123159866687688) (lf 7969876226739257507860) (lf 123159866687688) (lf 123159866687688)) (lf 1157564758318907584)) (node (node (lf 13758472331) (lf 8264961099116549947444) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319574676) (lf 129752774836272) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6778560549) (lf 1044925280483409956) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 118209782145159) (lf 123158993305676) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 140754334629998) (lf 4228309039) (lf 4228309039)) (node (lf 139104396091627) (lf 8781623064364780814404) (lf 139104396091627) (lf 139104396091627)) (lf 900815593925050414)) (node (node (lf 1368103) (lf 85221547048972) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 7969660049559096819724) (lf 128107668906121) (lf 128107668906121)) (lf 2007157) (lf 7527028273677414498334))) (node (node (node (lf 11074183301) (lf 810742496564248620) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 747687708499165220) (lf 61026184060943) (lf 61026184060943)) (node (lf 1024085) (lf 6125057705276382412822) (lf 1024085) (lf 1024085)) (lf 3162383)) (node (node (lf 1215997190170861574) (lf 1135006070466052148) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 855784546461073558) (lf 1130533261996294212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7986864231) (lf 1071947978161651750) (lf 7986864231) (lf 7986864231)) (lf 3162479)) (node (node (lf 729097) (lf 139652339056726) (lf 729097) (lf 729097)) (node (lf 9371810785588483047582) (lf 7231799291609604079624) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8855504637150434525356) (lf 140753058463824) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13422362691)) (node (node (lf 127005875364007) (lf 1130485979371716622) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713499443340) (lf 8560172032700990390284) (lf 112713499443340) (lf 112713499443340)) (lf 140204310421719) (lf 9371864810638310735902))) (node (node (node (lf 11208351879) (lf 112161729380396) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 1130537657895387172) (lf 62125695688745) (lf 62125695688745)) (node (lf 17248821471) (lf 882787995705966614) (lf 17248821471) (lf 17248821471)) (lf 3211559)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 134150821412944) (lf 1548467) (lf 1548467)) (node (lf 108807456308923179341512744) (lf 972885277557686320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3383707)) (node (node (lf 1302685) (lf 85221278351368) (lf 1302685) (lf 1302685)) (node (lf 125358017413317) (lf 882780298319101960) (lf 125358017413317) (lf 125358017413317)) (node (lf 16040943791) (lf 9076870070726705397868) (lf 16040943791) (lf 16040943791)) (lf 6641602571436743295004)) (node (node (lf 26940786647049) (lf 1071941932995690510) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890756680) (lf 8560027918612425900046) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2056427) (lf 7379481348182792060968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527172394363048755240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1044920335634071572) (lf 3154485291) (lf 3154485291)) (node (lf 16577650839) (lf 7969669061156398088212) (lf 16577650839) (lf 16577650839)) (lf 141304359002353)) (node (node (lf 11476770955) (lf 109962840309806) (lf 11476770955) (lf 11476770955)) (node (lf 4094074917) (lf 1107976778201088038) (lf 4094074917) (lf 4094074917)) (node (lf 1990819) (lf 8781397866791225835556) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 2080563219) (lf 13422461000) (lf 2080563219) (lf 2080563219)) (node (lf 12953559197) (lf 1130537662458789992) (lf 12953559197) (lf 12953559197)) (node (lf 9224444023324234301610) (lf 1108015258624950320) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080956280485314600)) (node (node (lf 125905692598437) (lf 698136016963354636) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852041) (lf 1153040260990173192) (lf 48933703852041) (lf 48933703852041)) (lf 132507124990184) (lf 1144000075715477532))) (node (node (node (lf 2483134469) (lf 8855401018067335692328) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 137998776270870) (lf 130303739125901) (lf 130303739125901)) (node (lf 2056415) (lf 972858889278717972) (lf 2056415) (lf 2056415)) (lf 3195139)) (node (node (lf 13758603405) (lf 8265006135112823734324) (lf 13758603405) (lf 13758603405)) (node (lf 1499191) (lf 138005084799024) (lf 1499191) (lf 1499191)) (node (lf 15638241445) (lf 1107975676206120996) (lf 15638241445) (lf 15638241445)) (lf 3228003)) (node (node (lf 963870385950048390) (lf 138552156323916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 5534653800828964536328) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639725) (lf 9076861041537218084932) (lf 139104127639725) (lf 139104127639725)) (lf 11678277678)) (node (node (lf 88858040197222780681601030) (lf 1044920335097200652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 6125057699778824273932) (lf 13758980235) (lf 13758980235)) (lf 13724904574675183108148) (lf 94568603549726))) (node (node (node (lf 1105927) (lf 9371756731943835041836) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 882795697320525860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1024029) (lf 8560027923010472411158) (lf 1024029) (lf 1024029)) (lf 3293455)) (node (node (lf 11745222791) (lf 123157382692916) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220062870) (lf 1130537660042870852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16577798375) (lf 8560172046994641551398) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 1269899) (lf 139653010145376) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 738665108900970504) (lf 17248559295) (lf 17248559295)) (node (lf 1957999) (lf 140753326932048) (lf 1957999) (lf 1957999)) (lf 16912769148)) (node (node (lf 1384489) (lf 85221681004558) (lf 1384489) (lf 1384489)) (node (lf 1958091) (lf 1062926485121794060) (lf 1958091) (lf 1958091)) (lf 140204310323383) (lf 123155906297886))) (node (node (node (lf 1368199) (lf 1135001672419541036) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 91269867372582) (lf 62126769446957) (lf 62126769446957)) (node (lf 876645) (lf 972859988790345750) (lf 876645) (lf 876645)) (lf 3326247)) (node (node (lf 12013723795) (lf 918839882737614912) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 17181139024) (lf 1564851) (lf 1564851)) (node (lf 132506789404841) (lf 118753162035248) (lf 132506789404841) (lf 132506789404841)) (lf 756694358065217564)) (node (node (lf 1843357) (lf 85221278613512) (lf 1843357) (lf 1843357)) (node (lf 125358017388676) (lf 140746615554056) (lf 125358017388676) (lf 125358017388676)) (lf 9372026984762366017710) (lf 95667980976156)) (node (node (lf 57727112224777) (lf 1130538755930636302) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309182611) (lf 7969741115451901263886) (lf 16309182611) (lf 16309182611)) (lf 141304224653501) (lf 9371729708147047514152)))) (node (node (node (node (lf 1335429) (lf 9371846801737359360040) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 1071941933398343700) (lf 11745452171) (lf 11745452171)) (node (lf 6510288983) (lf 7969732111551181389844) (lf 6510288983) (lf 6510288983)) (lf 141304358904001)) (node (node (lf 1155085) (lf 8855355985369596788782) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 107762541953072) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852597349) (lf 972867685371478052) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 30238650327059) (lf 138551887888456) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 1071986464089030764) (lf 16980091061) (lf 16980091061)) (node (lf 68727060930637) (lf 140753998102576) (lf 68727060930637) (lf 68727060930637)) (lf 864785697394393132)) (node (node (lf 99517413499013) (lf 738675560435449868) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012101) (lf 1153052355618258952) (lf 15638012101) (lf 15638012101)) (lf 1990771) (lf 9371909845535072895004))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 1062934734277804054) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728667) (lf 140747421122580) (lf 1728667) (lf 1728667)) (lf 3449251)) (node (node (lf 112711552966797) (lf 8265060178308352278580) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986405399) (lf 17181925424) (lf 7986405399) (lf 7986405399)) (node (lf 16443547845) (lf 1153040262869221412) (lf 16443547845) (lf 16443547845)) (lf 3228009)) (node (node (lf 188437) (lf 15033172052) (lf 188437) (lf 188437)) (node (lf 12953575583) (lf 5534689829625983565832) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091597) (lf 1062968266563715152) (lf 139104396091597) (lf 139104396091597)) (lf 864791194952532022)) (node (node (lf 88859811120685952352403462) (lf 1071941932861472780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 7969732107153134878732) (lf 59928820162629) (lf 59928820162629)) (lf 138554908754148) (lf 8264961087021922041886))) (node (node (node (lf 1543626759) (lf 7527172396562072010796) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 972867689868099620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827031) (lf 1153011674626949142) (lf 1827031) (lf 1827031)) (lf 3522847)) (node (node (lf 1433743) (lf 7896071254737473241142) (lf 1433743) (lf 1433743)) (node (lf 450601) (lf 118757658394704) (lf 450601) (lf 450601)) (node (lf 1958119) (lf 140748629082150) (lf 1958119) (lf 1958119)) (lf 3211639)) (node (node (lf 1302559) (lf 1130480481410842632) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8560027915313891016712) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 1153049062452035672) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7895918118056491204636)) (node (node (lf 57727112241189) (lf 85221681266702) (lf 57727112241189) (lf 57727112241189)) (node (lf 1958031) (lf 1153040261258608652) (lf 1958031) (lf 1958031)) (lf 1144050111280365750) (lf 6641602578033813061672))) (node (node (node (lf 9740205152082650513412) (lf 9298167914032467279916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333661736) (lf 91269867634726) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 942187) (lf 1153040261929697302) (lf 942187) (lf 942187)) (lf 3178801)) (node (node (lf 5704491029) (lf 12885590080) (lf 5704491029) (lf 5704491029)) (node (lf 1466539) (lf 1062968269717995608) (lf 1466539) (lf 1466539)) (node (lf 1080992019110461640) (lf 134148203872304) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 10940022812)) (node (node (lf 319523) (lf 1044920334828765192) (lf 319523) (lf 319523)) (node (lf 15503909065) (lf 9002893888271801679880) (lf 15503909065) (lf 15503909065)) (lf 62129856946225) (lf 8264961085922410414108)) (node (node (lf 7046766601) (lf 738675560972320788) (lf 7046766601) (lf 7046766601)) (node (lf 64327135043605) (lf 882783597659455502) (lf 64327135043605) (lf 64327135043605)) (lf 1139548161054703804) (lf 8855247895680004816936)))) (node (node (node (node (lf 1335435) (lf 9298077839840896450600) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1130493676490096662) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288969) (lf 81369229557780) (lf 6510288969) (lf 6510288969)) (lf 141303419248833)) (node (node (lf 9887797121270128132100) (lf 8265105211006091182126) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460757) (lf 118757658394672) (lf 134702859460757) (lf 134702859460757)) (node (lf 7315693637) (lf 882795692287361060) (lf 7315693637) (lf 7315693637)) (lf 3293521)) (node (node (lf 118209782145171) (lf 1135019264605585484) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1130538762238869612) (lf 1564735) (lf 1564735)) (node (lf 110016824881924623630630988) (lf 1098986069003206724) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 1080958479508570156)) (node (node (lf 8412526040113757855906) (lf 85221546786828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012041) (lf 5534689831825006821388) (lf 15638012041) (lf 15638012041)) (lf 16443662515) (lf 9372026939125384740892))) (node (node (node (lf 13221568645) (lf 7527055302971760164908) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 1130537656955863062) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794709) (lf 1153049057888632852) (lf 794709) (lf 794709)) (lf 3293449)) (node (node (lf 9961448981879698046982) (lf 963869282075836468) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015642742935) (lf 1130522266879852612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 9076861023945032040484) (lf 1892455) (lf 1892455)) (lf 3195245)) (node (node (lf 729111) (lf 8855446079352376918102) (lf 729111) (lf 729111)) (node (lf 17114325175) (lf 7969660047360073564168) (lf 17114325175) (lf 17114325175)) (node (lf 139104127590573) (lf 140751984590928) (lf 139104127590573) (lf 139104127590573)) (lf 12886237248)) (node (node (lf 100616656707719) (lf 1107970729880502284) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871749) (lf 972854491231944716) (lf 130305886871749) (lf 130305886871749)) (lf 138554908639412) (lf 105563719991326))) (node (node (node (lf 10134560903) (lf 9371846803936382615596) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 1062939682415673380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826975) (lf 972859988790083606) (lf 1826975) (lf 1826975)) (lf 3260709)) (node (node (lf 1171597) (lf 8265060179407863906358) (lf 1171597) (lf 1171597)) (node (lf 1405158271735988264) (lf 129752774836304) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1892519) (lf 1153049059096592422) (lf 1892519) (lf 1892519)) (lf 3187075)) (node (node (lf 12819095703) (lf 738675560167014408) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 747672310303211528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735783) (lf 8781713156148537688168) (lf 140203907735783) (lf 140203907735783)) (lf 7527028272577902870556)) (node (node (lf 2751782921) (lf 1044920335231418382) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078755400) (lf 6125057700878335901710) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 9372058511608756486326) (lf 8855211866882985787432))) (node (node (node (lf 13490004101) (lf 98967723868206) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 1044926383417786406) (lf 12282405043) (lf 12282405043)) (node (lf 1925349) (lf 1153052356557783062) (lf 1925349) (lf 1925349)) (lf 3178809)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1130537661385048152) (lf 2056363) (lf 2056363)) (node (lf 1080992019110232232) (lf 1071975465952673840) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 774711505823563816)) (node (node (lf 1466531) (lf 1071941932593037320) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1062924286098538504) (lf 1646665) (lf 1646665)) (lf 62129722695761) (lf 7527172387765978988572)) (node (node (lf 128104447385737) (lf 85222083657748) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564384979) (lf 1044913185855504398) (lf 14564384979) (lf 14564384979)) (lf 141304358953199) (lf 7896026211044618059816))))))
set_option maxRecDepth 524288 in
private def p24461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x368674c8da09d17329c04a837f1c223a2a71dcb53194e01bc71d4ea7827e3132748c58b0b1a3a42752c6e10d7d3a8e1d5843c9d4307f404245af89460fdc2d74e9f81863a7636f86468d931b643644e818446127c1de8e809d37378c1394e6d82ee39b274cc03b01093a562ab866f0d0e1b32731c15d0255192e12181b30cd21b6432580c301123a52727c571194e398c1398ca904463a52373c09506fe393a340c6e70d020b8a74bc37f0109025604a80631c962d4a732c4d11cc93a560718bb49d270e8c64f4e919956140c6544e5582ee076c72a4e8f88a611aa746c59b0ba939ae25485050b0e151a6d0cca5193e30541fa8cad0552368204ace6b16a6025465346a382f61a8a745ce9118991d1e70b80c28d5b37dc2cc85c50d5a19ba04ac4d1073e0df4745840f195e1d1c04a84fd095632b42cc8e8d010902561cf84d106fa103c657874514a607f403e8c89192a0ad446e811f01c603840118be50766090c04a8217111d3a2e6268e8b189a0e7c1608e8f1d23021401d813718293a3e6268caf056e07f416688dc9c8b19bc6558687099209147224e8d804a00fc01d8c9f182a128c14a83f706c218cc2d74e8b827e3292744c30d04693a1e26784f89cdb06cc13a8de39bc619921d2c4d303fa0e947364e85856606d273bc0451ced3a0e1d583d89bef05dc6fb4e61856a0acc7308cae9d03140c2914e1189a20e6c7084e7f895a011473ec39706d939ee24480229cf312a402283971cef0f0c1b54e75878210f2732c4ad1cc939ce22b843c9b6b119421342c1899e0e6c6da42bd857a0b0418146ad8d0e1b7234ac6e10d5a11ea0e5c17b039518ce31986949ce31b7c36a4e6f89a20e5c736c4ad09f9395e2568e569cd738ec6534e6999560f5c5f24e6782ee01546fbc4cb1bed39961cb84f69cc716346584e61881e313272cc17709a206d42648cab0b1617fc27b83710ba938ee72c8e3a9cbf08641814ded9bda1a4272ec02d1c79396e0bb84cb057206d272cc4d107360df4724c4051c91395e02483a106d9395612181b29ca7054c0208dc89c6738cc3374e51802200640814e4f9962393623484289c9701b4724c13b1899391e245856e9c8b1b342ab4e4382a6040a720c245036538fe2a2848b0b6d38f61aa84a307e60d8271dc147194937761cc8ddc9c730fd41b04e3788520dc42114e31896e0e8a31fc4c30b3217141fc83fb194a01bc26f837d06fe0e54718839d193e1aec5a986a700a600b431f80769c6b0ae41564e338d0e1af42724e3186fe0e542748499193d38be0158027176938b60b08e029c571a9c31f4e2980be0212167c4db00c60df2166c2cd05de0b3a713c4ab09f937360ba8dcc9c4b018c26b840106f90ab60bb82ac9c4717ac6ce85429c4300f470fc0630109387606a812c9c3705dc15a81e1036a37942754e19817e385e3348e158db2192a709c4871c2310141be4e0f802a00440944e0d802204aa156c4c500b606d2154c2ad05ce0aa2705c3311c1317ec6cbc6a902b11a8e03786a282630d0c6cb412d8262006409645bf82f2010c0ce45bb85ba22c22a6c5bf090216ea2a4c54d08fe1522703c33b058d381624780229c0703a40954e0188fa11fc2b74dff8d0e1af20c2c175005e08940c245dd81d2041a2ecc5d9090e177267accf319ea15cc6784dfd866a36626fdc4bb06dd37e60be8213004537de15a81b48da3006c248465f8cbe1b2c3684df584fe0c0a6f9c049020537c60bd84d9092137be35586388cb701dc32d8ded8dc218ea6f5c6b70cf71b6433d4de989ce379e0d98de58d561aca34fc6a70d3d378e36f86769bc31b7c31c4ddf8422095250cc29114310e8e1d18ddd807e0db22d0c4910bca168421e4ddb874213da1afc35506bd376621d83c69baf0ad43fd4dd582ea06126e7c5e51b9d374e1aa849907060d7a6e8c6450cb9373e2ce843c9b9b0a4424d8033030d372e24c838709d1372607481029b8f11841a2860a9b8b178c22c85d10c110ca6194811102b1370e282810a8beb0ce4305410b8bc217cc2fa859b09621242082c105002a042a6e0c04906d136fe1a1860c9b7b12b41b34dbb895e07ec27d4db98af613042754db789360612303c33f0c0d36d6201837c9b6712ac27c4db1850e0c0a6d7c27f059136b602481069b3f05246cf49e981d204ba306c5e30c191b4e0bc804b00451b1e36f86c68c6718cc36949e793d2279c21e4dab9b4a1ad26d4c4bb00960daa6d3c6a70d293696370865a8cc70a8408346358c6a198a6d1c14f0129368614a88c49b3f10f417681549b3b0eac1e341cd82f607326cdc0db04b53666108825a9b2f178c22e856d0c1536560bd84df0399364e34986458db21912360c6d90d8136462cd85b690a7184c2a088529b1f0c5c6c6c5e10be9362e37086908d47137c0e546738dc619ca31bc6370d45362634a86a70cc1181e2f1860680130024000849906be13a46c3c6910dc21ad26c2c5050a89360e10882569b03133c27b450188fa175a27fc4ff08fa140212fc2d105ee097a6bfc17d02fe0c0a6bec211047535ee0c58313046935e613f8d7784220c4c18146eb896e0db2355c6df0cc918b631686ab08f51b3e12786eb0ceb1b3c33a4d758d12194637386508d531bb432ac6a90ca91b9637386e49ae70c4c11b4d71869a35be37286e70d1135b628782fd0879) (q (ReplayFast.packedGroup 6 0xad4356467f8aee3a0233ec0551ca919be0ba8db68ccb12b46ed418982ea06220c1c1750305061e0ba818686b70d541ad435d86aa0d721b1c35506c506de0bb81b6835f05dc0d741b382ee06ca0d8c1770361195e1c38e388c9f1a3432b46418d0e1902318c6a70c611936353864e8c571b8c31546478d961b6a321c6d90d3909f6370827c8c7f1b84321400f8dbe003a23dc6af08f50b8e34282e28c571a0c171427d8cfa09f2007c62b001d18c6318800e8c5f17ac2588e3e8c1701b4709418589420612304c1ed1b9917d62f185f48c0b134c6dd40f3829a03ca2d2c5e50b49086e0be821a8bef178c30245f38bc618222f8c5e30c1507260bd81c882ab05240aa41a582f206920d1c1790345067e0bc819e834305e40d0450f8bce143a292c5e10be50e962f085f0833b05e40ce41658296059216fc5e10bed098e22e86e6847f136c1d241b5867e37120d4c5e31b8d05760378d9481370bdc17882c8812b1f8c04d805f035206d41ce8ca5028a3054074817b0076008c04380950732327c24c837f06e23aac7018caf02ae05742618be504c613a435986df0c8e030404a87e3013606a40da839d194a051460a805f06e23aac65784c306fe0e6464f84991c5a03a40bd803b00460ecc13184e90d6a1b843488a5314aa000471e82de836b1f8c04d84df02f6017c5298a5506fa1014205840d194a051460a803b01d208fa0d4cc89012a3aa404a87e30a4a0e6464f839d194a0dfc64484c501363a146e58c150d6603a436f8665012a13140bb87e30136017c1b881a9025606d40ae805917c9149664487e30136017c04a84e10c9a0b3c1be8caf09ae32ac3178ca51d2614945f2863f002a398a317c7e30136017c04a84e1028a18ba064c0c90045193604d8405194a025464484c50fc6017c27081e10c7e00fc01d8c9f182a192e1c38e848c7f080c0424525812a078426280591bee19bc34386bd09ca15ec64a447988de155a16fce4f1959098e04a81f3192906ae26281771cc206d20d4c7e30732327c1ce8ca506fe0dc404a84c5055e1f8c04d805f025e04b40748157182a38e4742868f03521b7c32380d517ca06ac063409b8fc60254626864b00c204dc09f8c15194a00ec7498ebb1d32038c07081cf176a2f9464a808900ae137c757837d195e0fe426182b70a4a327c1aa8031013618fc6568eb908f213942b885810af632a46588cab0a0a12c4711409b8fc6192c0308c4d027e329475d80e3176a04dc60a8c95012a03845f280571d5e32bc2618525193e00c415b80891d32073c74986d70db61b5437086cb0dbe190c35c864d0cfe1394061826904c60b7c04d8ebd851605440824ebb989a04fc652839d0fc53ae632584df0fc601841be83ff08ae05ec5298a5501ce08fe01183b3087908e611c82e9047d3a462b1858e8c9731346448c951d22192c5f24eb78ae6138a325c09503ba1f8c02d84c502ee192a317cc1504063a6223cc6b50d661b8436f862f0daa003c23c85c49d6b00fc1cc80849d6702240614eb18ac6164a71cc0351c7137a60ee8de89d5f0e7420182ce9cef14142a14d79896639da35fc33b1af114963f1803f010a073c749809506da0da425983b51952160427286b50dc2038c07086bf0c862ed45f280890446028422785249d5703a47554ead8d0e19ba366c1f30d9938ee0f08e3a9d570b140974ea983ba3252749c7e3012a124c24c8e929bcf07740bb8db9048a379a753c3ab07913a4607087e29b7f13546df4de982ee09142bd8de89d1737942734e85806a372c6c38e389cd307846fb8e619bca13a2087c10f018139662028e109c730d5424c8e389c9f373c21e80f107e1392e076843c9c9305dc12681b286c30d541b047e38fc63252722c4df06f939060bb81b49c7705dc2628e849c5f0c5c1814dbf8bfe17525a9c46f09cd1f8e5a981470fc536860bb8e408fc732945a98e491b7e2d4c04a81f5027605046268c1500da03a4701812f02ae0cf40ae8be500a21f8c1be837f1ca62ed4717808900ee368406047e397ca025425f84db09be135c1648c891956097413f82430af61f8c16c8e6c9c2301b41be4dff898a39526f0c499098215ec2734dbf812a13841054da19bc2191a653c6411bfe139a373c56d1b7d1b362c084e68d6319bc23d86870d6111de0368e1087ab0f5421e43a580da103c1be40958dce329c04a837f1c76018c23b83a51cde36821d2c6cd195e0e946448ca709a202541bf8e3b00c60df473083f9099611dc65685990b8a1b6c365866b02ee073c0da81b1192a01641228e688d9b1b9c652809506fe329c2688e3b00c60df42078ea688ef0e946448ca709a202541bf8e3b00c60df473083f902ee12ac27e84f7039e15c464a8e45195e132c725805917ca0f5c6558245036219bc34386cd0dba155c23b85c49c97329c268809506fe38ec1d28c89095613f47228e4b195d391665384ab0b3632c41d28c89194e134404a837f1c76018c1be840f189a016c27e8c9509ee15c40e78e611cb2162c7488e449c9713dc0e78df7192a199436f86771c9e03841218be49c772d4c72583a519122d4c65384d1012a0dfc1be83f91cc238ec65686ad195e0b046528389193e080473746ad83be015426586ac9c7702541bf8ca709a20e94255820109f90e9604a837f194e13440378e3b074a07f427e84ab1d16) (ReplayFast.packedGroup 6 0x301c6a68bd90702087c1dc8089105d326e0718bd8991b00dc2538c4b0522315634b8635030d312e1fa8360989302245ec4bb586fe343c1cc839f1a5e35846a681dd176930562668e16982716146a64bed89a612bc0e581c903461afc0d04be98976068a5f3c2f104752f8e25d81a097c3115c7414bdf9cae34ba3ffc2cd05661ffa5dcc3d71acd2ed626280dd17b22e742c28d0e976335346978bb1180e343c5d9c4c517d12ec60ee8d0e975713140f181b286bb00d41ae46cd89be035c0e440c981d20324701425384a61b325cecdb70db5168e1f785a301e51b66145810484db055c0b940c184da03041bf8095073e0e645f38be301c62e741dc86db0d26190c36c83e284db09b41cf80c097430ccc1a9446f88de323234cc4b30c930f0c1b7462584fe0a8a1f0c4dd039109b6060839d01820dfc04a826d18aa2f7c64b81f30b0a3054276426d84da2fb4351806109be072419d824101820e640bd837f012a01fc071864914ba296c6518c99177200c41dc8d9319721a641e782510ace15b42b18da300460a141818cbd06a217bc31284631b3a0f842a1869b0926362c1af469999762ed41f1869b0d32362c363835f08de11b42ab464984da03041bf8095176216140f98ba10ac613b43248ca497430254060837f04da2ec42c2824100c205ec5f081f309da1ad46c58ba1195a2ecc36d813f17552ece6258bb300ae3aca5d0c0950b0a07cc27686b51b162e846094bb1867609046498a4d14962ec404486db00620ee434786931d3a191432180c5018602741f083e302ae015c0a884630af231240b98c9d19360aec1a8825106052f8674e86b317c1031e215843307b1031606380070189323612385568bdb17b42a64c87890a150a642c45f02c9304e0a28c12811f1434047821a97c307cc2764bdf873a0e7c6594baf8db60ee4644426d84da2f7c04a80c117c20dfc1cf839917ce2f8c26281dd0b0a327c35a8d8b0db6038c5ce426d81820dfc04a826d190a0e7c1cc8c8d01c6321c2c28dbb175e0f8c6e686da9b27127c0448031044620be04f8d9306bd192620b882e84db0254060805906fe0e741cf839901c609b45db8cb3192e022426281dd0dad09b602c8dcb04da13140ee858519521b5c35580890d66327c5d9426d848601646518bb9011200c41dc80c30c923a746c5863f0d320d7c04f83e308da09b436b4dcb9932324c5d884c519321b6c6c586b50daa372a70dc46302e5376e26684a90b0e13e26cac4a909f135b6231842299630edc6e94c899b9a0f8a62ac39d073232821aec3f506b9314e1d583c498a30cfc1814c4f892a15fc2714c4780b638ea5d0c6571741305635a8d8b0db6038c5db4ba18db62e825f6c08301812fa665485851b292f6e0a98104818332c40604a538ac616423d2c49709d11b6e0188a528d97190c35b84ec859f15c41f142ad89460d82060cdc5055a030404a86db17b62f7c5f38be10b0a018c0ee84c500b60b3c64a8bed17d238d412286ad0cd211bc36546db855a030404a8063192a0df425f82030db61b5460a8beb0f491b6e6278c470db6077462447a59022044c3d24c15902204543fd4beb88be0cf40b24b53848606ca36dcc4f188e314402c824d0af206cc33486ab0d921acc5a98556855b30541568cb117bd0ab60608c1517b6025436d8dc517ce322403182cf192a131401f8e3117da2fa40428beb057215e40e784971c660ab260accb11829313604486d6982b02540608c150db51b5e12186d6982b018c1be84bf192a1af41678c5300ae080c042803f007231346b68c150112090c0618e150cd21b540d94c539bb6313c6238c5118aa38c40f080590af209340db8c530d56125c35984e49963018472246db8db602523a3c747035d1b6e658803f00c61af436d80849c2f162c27b4e13899e3a326ffc17b004537ee14280f29bd30fdc4834de788da0d7a6edcc4f0706312a6e6c6430d2532c603186bd196232841c18cb289db13b423684ea9b8f12cc7534dc580c61af2647c3af1b45097e19d825e98ab0acc15a8c5490a718c433646e187720d7a060c05f0d7a030236cc58517c1030604a8853002a00fc01c86e10182017c1be8e45192a12fc095812f02ae0cf422f83d904ba0eac36c8be7173a2f8c5ef8be10772077440746d98db237146dd8c8f190a091c4444dc59b8e07741218ca31b8a2ee26e3cc9b19262ec41268dc58772222236cc6d9101e2f946dd40c180be32246b6808906fa391425f8c4d00b204ac0978157055e030460a8e15048619a40db4dbb975e0ee46434db79b0e327a6cacde5193d35b65dc8383176532c61c68381194532be32881588db32f846428c9b1762016436c4cad81d238b40118cab87660f62654c059048613140d94ca587ce1a7c35d4c9f8932139a64ac4d706f932265f3838317c531366468383190d305664c838319252f9602c82430366385c0634bb58b0a15f465d4a55895213da529c3b91ba5229e16a88a690a7017c37080848dcf125c27646e389660daa370c05f0d7a1b6a36fc4ad06d91b6e72282028db3022412686d78186385c0d946d58daa32640ec8c8c8dab07840f98c848d9b13640e446cb8d92155a35ec4d106f91ae62628e1a8d5f184442946ad898a37a2353c4950d991a762628de68d231314734468d809637ea343c5e71ad91a160288dfe8d07))) (q (ReplayFast.packedGroup 6 0x19f620283951c8918ae239803317260a345ec8027189a01da302c47300662e4c1468bd9004e3134029807709d711cc6b3800b1ac213046268e2b0d7635342bc84ea8bf312ec025836c8ab71aec2acce2b00ed1546653807688e7002c6b0846f80660d2c5c943d588020ffc21e428d801635840198b93051a0d2e1c88d4c85630ed41af428d851a31340198b9301be301c028807701be301c6b3800b1ac2130462686391c561b1c35d8d0f0af611bc273428d9a9a002c6b0802500662e4c0158cbf005a34bc0148c41051a35a424b8d67098231342bc84e70d6e190c1f183b51b520e546dd428d89760a841b780b10349002e0198b930016014c6f58c7c8017002c714422b843e09ca005cd4d00662e4c146822b00150a360198b93071e0e145ef8d588017343c6b38d4d0afa31340198b9300ee18ec31e8d8b0c860a340058bd8851b0a340238049197e3a14697428d851a0f8a147c1fb17d90a361da83b91a5e12b4624427d87a20f5213cc4c91b41002e06f8c0700662e4c005822b805a00a46978c411cae36ea005c0331726343c6b3824700a231345d8863b0c72369435586c7045633842698279001611cc2b88605197e00340458d688457132433e408b85263a7a006c4ab09ed002e6878d67189a091c0198b931c4a01445d8863b0c721b1c31e867b1d3a0314061800d0016022c115857104f21aac6d28bd9066215442fd8b530dd233843028cbf1cfe34bc2538187051e0a34315422b9b4a09cc13a8473060a0d2c2fd86e90dda19cc315865504560a340ac8187056211c413e4279989a00cc5c980511a1e2ec431c8e9d1ace091c061808b018a134431e86430cf61b1c1bf8d4d0afa38ec1f3827304ea3384231830506920d2c0378d6b08e617e470585fb0c4e043437484f50c56072c0e482790d9511ce2ac84730ab538960198b931a1e359c1238051189a009c0448e25176300cc5c980771a9a0e141c78d2f1ab2395c23b8bb09d570ed4754c4a706bd38e626480271c713a7e25281869d2f0a443f94e938066051c5c94e85894e1b82740c3ad0a1d39a613f82ca9cc331040198141172539560a08c409c7f011436f4e299c52310271dc4c900aa38e612680771c6b37bc0d94e23870a3532626cc4d1c463582716c39b09f938a60198b93026a050c63e84771ab1389674f86389c4700cc5c98deb1c2f04ec63e4deb80662e4c23b8dbb828e35626d5c06b17d932e6019813b1725313601981f7172531261cb836a97b7137c0e44bb98c860f8a5d8cc7d026e31020cec059189900ce0ce8d0f176233840ec8bb91ac200cc2648d6708ee0f5c63e8c0700b60acc12181af0cd2385406180e3189100ce5ed8032993700bc10f8dd497b706745ed8cbf094a129c64d4bdb977235846878bb119c207640ce81ff197231f416682b3100500ce5dc8d611a1e2ec467081d91b7631f416682b3194a199c6d28033197e07fc4014033977235846878bb119c207640ce8bdb1a5e38c472b8d6918820a540194bdb9762338468781d9006e36ac0c38dd518820a2c10f8bdb17b136ee5dc8d6108ee06726d5c0350522061a65cc3a7007a07fc71440338066061a652c05b056639025dccd0f176233840ec819d098a304c65284e50d661aac6548bb9180e016c1eb8c7d1ace101412281b1055e3872652c19d0932125c64dcd2f1c6235a25dcc4c5195206cc603824517712ec60ce839d197207e465f8bb1033a0a4c6b48e311a5e343c6528d6103e6304c6a6838309da1ad46c586db19352ec66528d61197207e465f8d0f03e62ec4030819d163e2c746d58d2f1b7631046d68dc101da39141d58401087936ee0ce8cb903f232fc6878ca51ac207cc24d8061163e2c743048da50d6a35342c284e50982359c7128c9507fe0f3c21e4cb99762018474c8c4119720a541488d69197e00f46dbc4b9034532e60308d0f194a35840f98085007e00f46978dab197d32965d88061033a343c58f8b1d074e07f465c84d31d3232fc7138c4103ca35a414b87f8976306746528bb11ac20e9c0fe84d31c4d2ec60ce8ca51c6234bc1458d0f03e636ac5d88cbe9b5712646878037030e369460986b509da0e0c6a64ca5851601840ce8d0f1ad2329465f82a903ca12946db81fd1ac236ec6098e4507fe10046a68deb1a5e00dc1c181871b5613b26f5c2a9163e2c747518dc09b770e740ce4db7833a0e7474c4ca5833a2ec60fc803d00c20e7426f86a31c52072413f86cb86760b2a0cecd0f163e2c746ac86cb197e00f40318ca51b76358470b83991a5e2ec467086a3033a137c0e486bf034212e46b483f303e6209a0cecbb119c2343c6dd8d611a9a16146db8ca500c61b2c65f803d033a068c10e847d039209040f98bb584e637ac2764bb19c2e0e646dd8d611b6e2ed45d84e1780c632943658cbf007a02126e5c3131af936ee65280630d9632fc01e839f010936de65280630d9632fc01e8e96994b1b2c65f8d5903fe3584652838d1a99329668786cb197e07fc6b08c1303f233840e784ed0d661aac6548ca4997701840424cb983fe00f40308bec995b12bc0d04ca581c2301a417cda50d6a139a365cd4d1a1e079441781810d96038c5ec8239043e35641cc841f08362162365c3990d9632946b046cb9ab2343c1c685850d960f9a652c03f0dbd20be6978037094e356468780e101c6) (q (ReplayFast.packedGroup 6 0x2b241de87da817b26dc21d80bc93cf12844db81cf030a19846d38ebb007e01244bf87ad8282285a05ec3c915c60eec21d814d086210dc0a5883f0f5a027c05e89e7028604d457d8a3b080a398a75dc9b7004a10ec0a483cb15920ef43b5835f06c63aec4bf803b01ee285a75dc38515c52c5e38d82eb05fa08ec21d814d0292053c369803d008e0f2c58b8ac9136e25fc50b83bd04461dac75d81911d9703d44224ebb8fb6076c0fa8e7f950e2c2c723c4d303912c5e21d814f029a1b4c1e5871b007a009417582fd04762c5c7238577044639fc1de849f0cfe20fc43286c3048a369c1af8eb912c60e1453b4eb98392134c2c74e7f844625ac6ff8bdb14e537fe12281db0fa92c5e023803d029e053436980250322391c58b896b0282280a6f1c245099201541398de3036532b620182ca962f088c0a483bd093e19fc41f876b108a1b0c1228da706be0d8c07d89fb12b607ec1c58a0e8e373b2465682eb05fa08ec0a682f3029e39fc75d871b1bfe095a38dce55029a053c7308eb90e362c5c1228dff15051c6e730871b029a053c1dd8ae3048a37fc53b4eb99cc205340a789b7048a37fc4cd4e559d7239544d94eb9843e088c52f4e939d26091c1218a869d2710ec2188437139609144f34e7f85d60bf411d843b154e39fc4cf4cad85d60bf411d843b195a2a9c4cf8ec91cff0f2452582250e360eec54d4cad9d920bcc17582fd04763a4c1eb82551cfe05340a78eb9195a008a763ca730486274a75cc99b131e265c12182211cc132b673f822305d60bf411d8e7f1d2632b437f848308760f2438d8eb91d8132b6749843b195a0f247634ec9829a053c7614cad839e266c0e881dd132e32b44d74ec7829a053c111871b1d820eec3698a7703a20252762cdef00ed3b0e0bc80228e3705340a7871b00453b0676083bb076e268a760c9a7077a2ae275fcebf03a2079c4b14ebf948e076c4af4ebd9d7a07a40ee8a469d7b296c0e88a7e9cff0bac17e823b1d2605340a789b31506008c0bc848314be087c0e886ff1cfe3ae45624ebb88760f2275cc43b1d3e0f241b54e9f87320e5c1024e7f85d60bf411d817914be26cc10f843b06ae0f2c73f871a9d2705340a78dfe9cff0ee456f4e7d828e26aa730c14d029e1c4c0114e558442265a723c03d008e255471dc141132114a62948533092138be0be817b04a938a608e81230045069615081a48a6314c429384909c4b16cc2da84909c47121c23e85bc9c2f10cc2168410866f0cdc1a286269a5b0e141c18b90997334845bc83911a59097618e852483770ba417281bb1971069625c81a484b3097417882589c17035c2b1825a9bd70fb40794dc58aa636ee19885fc9b570ecc6d14da1890e391a6b5c31d1b1935a62b180d707b114d61d980cd1b4514ae29a852b09212f6618d8bd89ab302a46ac4d678422035c2b6834304b535862a985fc9ab302940114d4d83160802697c27f054d343e259836c99c3170408682cc997f13540854cb9819e09525ecc61917b131f60c58c49189717ac11b4c4983160a92620c3790921301e033802297b314e46c64bb18a7602c411d4b93866217ec354815a8dd70bdc11b46d985e208da365c915083a24e2340c5c30bf5067e25c819e8ceb01243714671821a1704165466383720952237c4a719350d2e01e81a0864f079464d42e3873e3712156c39b1a6d09ee2de85b704fe38ba129c65b1935093e23681b2849700ac32d882e8493131402a8bab1c8209ec193824f0cea0b8a019c4c509361614273400b80160f5c019415187ee0ab204ec06704a500ce375834b049600cc5c98c0700a20924697802d00ee18ec31f8e6102a2054c5ec8089013a0ee46a6434b849600cc5c98c0700a20924697802d00ee18ec6d28e610696011c65f84a70db2061a1a5c0331726398409d8dc918f9092e1248d2f0066388c5c942499cc211bc67080331726301c02886630dd63a4c6ac8e571ac21b2c65f802b069608a624d802b098a014431d86391b4a1aac33781870d0a2eac720827b0612092412586810ce208a2365ce6100921b2a375c46f19c200cc0ef8b928cc72ec46b08e610092198c3758d69092e11bc67080331726078c6038089004e01441b6836909760ed465f8c410c760d2e1a58076988300cc5c980270c7e369404e8ebd030d198e2378ce100662e4c5d88d61098a301c0f1837f08e618e435580511c8238ac35d846f19c213140198b9303c6398402482b318fa13a4074849b092e32fc3318d689763398425680491cf92c7e01483891895181602181a088df00cc5c98e1700662e4c68781f10c0a32fc015846f1ac2301c0288bb10c7636940a381411ab2310472b8d2f1ca6129c64d8bd88c0b00cc5c9846f1ac22c7c58e81fb0c0a36ac0238e549827011c25c82a1034511be23780331726301c0288d0f03ea3124697802d1825329e2c284ec989300cc5c98c071a1e01446244c4d808a0da2624c46f00662e4c0fa8c49182701dc71586bb182613b2624c033172600940158cbf0d9712ec3658bed872a0db25efc39506d120be24d8c9a8dd3158c0e4462b8cf609ca2a8c49b0aa1181665c8c7c89d7126c260857b105e326a239c027051b014403b400b89d6181463e8473051a2f646b3800b1ac213046268033172618ac027805519c235342bc8b9d1a5e19f4365ce931ab1) (ReplayFast.packedGroup 6 0x1bbe276858512dd0e9e26281f3029a053c6c58da50cae051c4aa896312b611bc0bd895f008e008a05ec5051be1020604083a7017a2a8c040899f05fa0bac3af877f02f205ec11a8a4b14de080c017849b03da1314377870709d21bfc35a80991b160d7c1cc8a968eff02f455180810ebe1dfc0a6814f00451dfe01f803d00762a5c52589ff03da3232377c14902f21bbc0eb8a4a8ebf0e3454d43a1898613a2040c0bd15460e8404081f712ce00f473f4081817a2a8c1d080810ebe259c1c88a9a8ebf00fc54b8383153518d60a6814b080a04aa040c0bd15460e847678025133e10ec0a48e9f007e00f401d8a97149627fc54d83c70db60ee434b8635030e03d43af80810efd3a7e05e8aa30742009454f899f12ce3a7c76580769d9f126424d8a970096292a766c19704693b2e31d8da51b163b2c54b86db15353b2e0258049149618244ff4e9f829a052c02a805314de289433e840502660b1454b8a9b15620ee426180089cff07b452543a187422a7a702c14d0292040a349c14d029e38121d0c0bd1546001c17e814d05d6053c011817902f6120c2468235149629bc26281d707420e5468743a19536267c21d8a97078e0e0c5ce85710a8d062636d86930c860ee41c183e2817b05340a783a1004605e417582fd046a12340bd83a1000e12a40c480bd09ea151c74f8dd8817b05e417582fd046a123425480bd0a8e0db46ec4189874239ec00384a9087610c40c48967073e13ec2c3870b81c20f620c4c99f02f2292c0bd8a6f05d60bf411a83a11cf6001c0a481d50dfe1bbc0c480990e160e5c6ec4e7b829a053c73d43a18742073c00384d1095202f427c49078efe03dc4834e55890a152a1d3c14712cd0e861d383a112ce051c54f4b17828627fa1d0c3a1152e0e9c54f803b13fe0fd44cf8a9b1bb20ee403e8818874f13441d08a97004a267c1d3803b008e259c5258a9b070a3a1434b84770c8228940298076874f27fc1d3803d1caa259a1d3c3a1000e12a402683a709ee02f400343a1800e12a458b83a109a202f427b4ab589521fc62c384f68e370ad43f84189895213ec05ec58d1569001e38d80bd03122a5c025803f1496259c0f5871b017a2a9c4cf8189152e2c5c0258a4b044a00fc4b38025030a197433086451c5639fc5518a9b07760e4404f800700ed39fe1d0843b079236f272ac477026a289258bc04913fe00fc72a8966831302f44cf8aa70e3606241128b17149539560a18a9e831302f438d8189162f00f40238967079705044ff418988760d5c1e580bd133e2a9c1de849f0e36009417582fd047606244b38a4b077a127c0f581850cc2369c1af876b870a2a6a0c4ca4b02921dac012803b13fe03d40a481890cc2369c58b8362817b02f438d8ecd12f600f417582fd04763b2c56289b31caa00ec5098adf08760f2c1dc8e7e9d9b02f438d8ecb158a00944d98ecd14be011c6ff4ecd83ce11bc3308da71d9a3a1456f4ecd870a2b7a765c03f009225ec6ffc14114252c5e07b876a8dd3022404f40bd85d60bf411d871b017a2c5c4df8dff087600fc1e586e9007e00ec50182231d8239fa374c43b007e0f2c01d803d04460ef475d89f7140e160c432807d0fb607444fd84d90dd13aee0a48eb98ed603dc4304e7f82921dac01d803d05d60be41518eca9bff10ec4aa803f007a0f2c72a8ec110cd378e644835e962f2c5c05e4d938282282a581c14716052c5e03889bf87ae03924ddc14315ad213e1af883f9bda01da41dc3bd1b251b0e3618da706bd02f617e82f3017a1c5606b825a8d8b1b14025803f12bd1b164b5803d149d1a1e0248555828227da05ec71b05d60bf411d8b171caa02f42bb86c50aaa257c34387151bc6291a38acb170d8a1554343895f05d60bf411d871b017a15dc72a87150416051c09d8a5708ee287238aceb90fbd1a1e4af81cf1d7e07d40e484d314b515563628b170aaa073c75f81e703d2072426989768aab12842aa86c505d60bf411d871b162e02f42bb85031caa061432e86c10a460eec4b7855505d60bf411d871b162e02f42818e550aee12840c2865d0d82148c1dd8ec10e3601242cbc141140d155636282eb05fa08ec38d8b17017a15dc72a8431087610dc3438025132e255425081e71baa1964355883f0aaa266c02a82788aab140c2bb8997094200940f38dd51b4a1ad432c8175002e0bac17c8dff135e134c0e6855513460d5438a862d0b2e124425584f113760a9414988488e2b131c4df82c11cf915564cb8175002e0bac17c8049095a264415184910522165c38a883b0c5a131c2aa89bf0b92213a6ffc4c109ce0e2c1c989a31356012433e89e7932204d44ca483f85d60bf411d8dff0fbe3ae44cd46c585d60bf411d871b162e02f472a86c5132e20fc0e781e903a226bc723899a907f128401f85770a0600944f38dd48d8b10ec38d803f07960bac17e823b162e02f42bb85031caa1b1441f84a1030a279e32e86c11d82148a41fc03f149e0ef403e87da8d8b00fc2bb81cf0d8a293c1de883f10ca091475c8a468d8b073c01f81e903a21b141de8ac11c8e29ca362c1d10942073c01d85770a0600940a4876b0a46219436286351d72062407a89fa817b395421d89b714c6279c05e897f007e0f2c56483bd0fb607a40e88e7e817b279c4db80250876079c0c2865d0c8a02f450b80490796)))) (q (q (ReplayFast.packedGroup 6 0x8d423c84771cfa155410f8769089a215a33cc147157915560a38a5688f310c421d83d908f2155409d89948aab087c50e44798176052c17982f90f56035c0ae82cb0ba217045c9885e859f001c0a7814d045605ec011808108760bf4175843105f21b4c1cb8049046a0f64167847906ba0a8c71d8679043e155233cc1490ed2210c07a8677828e282a1aec4df06ba035c0e644798102001c11582eb05fa053c0a686d3046a0b3c218843b07b2053c0a6817b0046012423c8a07137611dc09a8a2c88f3053c0a6817b004601241c780d702ba364c1aec2f305f20b0423b82ca859f053c0a6817b00460124369835712aa25bc4bf86c50afa087c4ad82eb05f20a8c148884904ef16344c5422b81020bf40a682f3029e241c115895512de258c13b82cf137e095c4bf8245099215f41ae86d312be00bc10f82730cf219dc6d286c708f237521aec96312de255421d82f305f20f1c4b58381077225cc1608477130e0b444ae82b911050b3e4df82770456258c4b78955120e020417e814d05d60bcc0a7825712fe09142be82cf0da60e5c11a895f043e20f2167c96f12aa10ec1e3896b07721fa444484f5112d09de115896303b20202115c08103e208aa125c14314f508ae0408907000e12a421d82fd029a0bac0a7822b133601541258277078e1dfc03b86390d5609e41ae89b684ef092c115899b00aa02040a6814f0da626fc3a189b700ee37bc13c424b8456269c4838385071e268c4d58e5708ee279a115c90709a20b3c115824b14ee0e3c53d8e5708ee27ec09a8a2084970b3c48384d1045626fc00384a904ee2b8c1c78afb1cae11dc125427780aa0bac17e814f029a1b4c11a837f004e02040a482f30296153c12284c904f2095c33386691b4a190c3b2857d1cda0d240b9846304ee0f923b2c14f029a1b4c0a48095043e060c3b28e6101ea0124503422b86fe0204003843b078e216c4ed8ae700aa091413c86670cd2369433d8a5504560e14343809484572ae4527857d045529560a6814f02f2008c0238a550b1a165c1c28ad494ab0dfc52a4ae794ee0e1453949db95c60e14564485b800e12a417e814d05d6053c28285870a8e13ec11a818d1d850b3e0408907000e12a421d82fd029a0bac0a7885b078e0b3c1aec5050b0e151c11a8179004606346ed42cf804e13440a6814f13b605e4011804715ce015403b863b0c7218f46c586ab0c8609e45718ac9142e0ee40a8835d16422bec1cd82cf00192b9e4ed814f029a05e4011804714d727ec09a8143144211dc53d49db804e276c53b8a73148e11bc51dcd891d09276e013805500ee18ec31c8da50d5609e4531846f1591216e0408907000e0bf40a682eb029e1b4c1cb8235137e276c02a885a93b7053c0a686d313b6216e53b8a87148e15f410f885b0b1a2a4a4edc02700ee18e4355814f029a1b4c13c8a63043e08043ec4907821202044d7897715b629fc48389bf1615241e02a81db004e05340a7857d048a09e4334866d0cf638ac1398077043e0e1452d86d3158120be0a08a0e8eff009c01689a2813f374404f47438056009c4cb468783ce11ba0d2c047034913ae26684f684ef0ed41b34109937e04240a6814f04ee1b4c1d3c3a707160e4455c43a792de0e0c4b54277821202040a4814b074e25544bf895f12de15ec10f81e9105e0e3432e89730cf609dc1a4817308d2262a1d3c14d029e0e4c0fa838b07222ae456b89a715c602542bd821f105e197433d8273048a29dc0bd867d004628b40248135140d092e50b81351475042604083a703ea042412589ab134e161473f8997093600ac3bf8e2b0d76139c26089bf136d092e4df843b029e053412586d3078e02041d384eb0212138434385850e862af41d483b912111d0e0408109074e092c34385851da11a1e0a7814d0da62b5c5718ab90af62b9a125c081074e04243438ed304951a1e04083a709d607d4084814d029e295c04a8585137e298c2608b9d149e0e543a18687004513ae1d3808102123b2c270843b029a05240a78a6b15ae092c52b81790da6008c55e83c70752011c1dc89071415092e0fa824b09d6014457d83d713b529ae0408109074e3b2c7698a6b0c6a287609d8a1c94d7001c04083a702123b2c53585711da305340a781790da6008c0238ae714062bae31a813514512b9e0fa8ae70d6a362c76a86db026a18d45164ae79bc22ebc5714a6b8ae23b4c01381f5029a053c282858909ae3b4431d8e2b1b161aec5358179096a1b4c76a849115aa1b6c64f815109862b9c2cd8aea9dab05340a781790da6008c0238a070db6280a768c02708e601dc02986351da13b4e0fa824b09d60144029863514763b461eb89c49d9707d44d58e7f132e00ac3bf8e2b0d7615c474fc1f509d91dfe03b80530efd39fe0a6814f02f2008c0238991026a1dfe31a89948ab7156c64f43a7937e25fc26080810af60e9c4b5895512de07cc5ce475f83d220ba1d3c9550102001c17e814d05d6053c369823512be087c0f484eb12fe14141d386ef8b12262a1d3c4b3029a053c2a3896f0b0a216c38f836500450426040814d029e04240a3895512d61b4c4af81e9105e369435a814f029a1b4c4af81e90ddd04260408499029a05240f983a709d2192c35a8d8b1b4a051c4aa895b006211bc71e895f1306011c1508108874f07cc1d386b5028e) (q (ReplayFast.packedGroup 6 0x94016802b152e292c3b2c3c30e8f08cc05c47438412196a085c4370e86042a21bc43105e60be421b85a50bd617ca3a1c5050bfe16242b74729899209e40d9824d139d1c7e53f8a871bc229ca38cc071010201a407246f3800e1b860e786e10cb611cc1b586f303e204ec51246f388e6073c370865b06d6020403581df03e229ba32dc0430cb51b8623986e112ce07944af46e183d607c452546d79d7e29bc52581d512cd1b3621d843107b118ce26984f88b5f18cc2d7465b896a08cc0d0447380c6045e0718080804f00ec081400795be009c00380e31365009e2398a5f12f600ac55381e7004e278c028811700ee18e4355800713660bf432d804505e619e45418255040232a412187e7072e2c1a33cc14d029e05ec03780228cb711cc52f8ac508760f1401389e3000e26cc0a4814f0cf225ec1c280510cb611d410e80b9008237fa33cc2fd05d605240a78039046e02e232dc47314be079c5534475894e00dc32d8dd488e7001c4d9814d029e05e4021802300da018c33c897a822f0e441c2838f0d9a2c1c5628af7146e395c09a8a1280bb010c7644027800e037c4d9400780ba25ec01389e3012e001c032867880bb009c4f1809700b902fe26485790706075c5ce4027812e009c4bd8063000d009e04b802700de0202013ca8303be025c013843b07920dfc1c88385160e36f45624027811201445418117146e009c2398639017e090c55341179506009c02881170d9a11cc31d86391b161b5c3558e41055e11d236bc46d098a132c5838b1d047e0e5c3708ac48d9b0e441c78b0708ee2bda23ac14d029601b4094411783be2a0a05fc1771d3a1aac0d981af017e11d408b800e8aa307541c884c50aa1017602e80068d8f37341af46c5892a078c273455b874e156c55c468795362b8c13c8a768cfb01bc5ed4679827628da1b5c08106d603444ac43dd848a3a6c13c436b92ce0204037806d05e602ec17e825512c6090c1b5895d12c60bcc17c82c703b20acc3f2436b839e259c040806f12c601b44aa8089009e090c4ae82b30e8d0b3e25484fa821313140ce409980b21b5a040c109000e0264167836b01022b6c0fe8dda8103042404c817b029a053c343836b01020264363810902f61dfc55c843b078e0bf4175823507ba02540f486790fb601fc3ec83590fb90dae084809902f605340a786c501021bcc2c28007013204240bd877f059e13646ed81c90d9a0bf40a682eb029e008c01e82350e322ebc01e836b0cfa01fc3ec47198b0a0e0c2b1836b0cfa1f7a379c007013210ec084817b0efe0f1c1678ddb01021b3417e814d05d6053c56083b9004600f401d823514b6283c10f8eba8d9b0b3c00386c70d9a376c4d746cd81020264363810902f605340a7868702f61dfc4d18383029a053c011899703d200ec4c8899705d60be4151829100fe1fca363c1090d8e0262167c10901320b3c363c17b029a053c362c07d00451abe3af862b8c561972167c09905fa0bcc167467d958207a452743dd934e087c04a436b8d9a268a04cc6c705d60bf436282350cfa0424040800705e609543a180991d261bcc75e8713005e087c357875f0cba19843228da706d61b6c763436b896600fc33c808306d60ed4374803f1cf61dfc25983990e320f742c489f08d5f277c1218a7e87bb14142a2856f0e3e161413483dd0d5e2c4a389ca4704862722379c4a90ed239aa04cc74305e60bf412a82eb0d8a08d408481490eca120c38986f301321ca43b4cddd1bb11d9633e80810e860bcc17e825505d61b1411a8109000e10ec0a6814f0efe0f1c3b280230ed23af43d5821f149e0e0c52d47ab80fa1f523b4c43b08621da23bfc14d029e00fc011476581020bcc17e825505d61b1411a8109000e10ec0a68431029e0f1c01187651d7a1da673583d88ecb01fc03e87e68e870bf417586c5046a19f40848081000e10ec0a68431029e266c4c7899703a20f643b28023007e0f1c4d187431cd62ecc4d74765800e10c421d81090cfa0bcc17e82550d8a265c040899b03a2263c12183d905d608d4241870101061c9c6ee874388760f1c4d18e6b070626ba366c21f149d1b16084814d029e1b12363c0e1021119f6084814d029e19f4362c1790d0f00f4011467d94ee269c084808105fa0bac1798235012a087c0e880e104aa275c12187d500fa398233cc14d029e1bfc011455585261f5a275c0d701c909de10084fa845712a42c384ea82130424115827712ee15540a7814d02f6008c0248a0f026a28cc33e814315e51556040810904ee25dc1158ac1029e05340bd8023004a26bc56d855514b6011c4174555870a28ec34342778456001c17e82eb095209dc28285871bb607ec11a85471cca3762167cbdb0d9a096a13bc007095208ac26f827706fe0b3c2c684f6859f0b3c13b898b15aa0e14577447988f22af41c28ad688f30e241c78ab884ef001c23c839b04ee15542c68b028aab09dc23c839b1cfa09dc23c839b0aaa051c56b455584ee11e41cd843b059e0f1c115867901020bf417583b9028e2bec0f8857d103607ec11a8a57043e219213bc43b059e0f1c003808112aa25bc4bf896b0afa0ee413b892c88f310ec16783c70102001c23c895512de25fc4b5857d077209dc4844479886210ec1ec822b08f207ec3664479810210ec1158e45059e0f1c17e82eb0292) (ReplayFast.packedGroup 6 0xd844ad87df12bd09de0a8829718a9093e06f836a8457038c1004033806e129c6ea402b8066001c21d843100560204034810b88f20f62015c0df00560dfc0038033009f134425487f10d9900ae38c80df021619e4015805500a2272a015c2f3021619e417e82550456053c0a6804f004605e434987190066001c73c86f30582161c12789d314e6293c121802b0e4e01dc1b8863915aa1aac6df8b5309962b42127c1790066001c73c810b0cf208ac379802d00ee18ec31c8d8b0d560b4413b83b51d520d7c389824e84ef1bcc08586790066001c73c817905a200b403b86390d56134411584a900e205240a780b9043a09dc23a83710e2606cc0d784cb055e176c53442d18292053c52383cb05a211d2027c7190066001c73c810b0cf208ac3798149029e013c036806908f23a4c160823301720ed4251802d00ee18ec31c8d8b0d560d7c24d846d06ba06cc54944a3827628a224dc02d06be11b425181b3151511e626884a90b0e0dd427b42c188f20b0455c8687005a3b1223cc149029e298c564802b08ea01dc10e863b0172362c75542c18292053c2be82c1043a02e41da83cb04f22ee433443cb948e29cc015883f1d510b061ee8a4708ea29ca158c1fb0cb508ae160837f056201a44e7810b0cf229bc02a80330de6001c1158aab0e5209343348e1507963acc4cf43cb9cf21dac54b42c1856201a44e7810b0cf229bc02a80330de6001c1608a9f073608ac5558e390e52267c33687690ab10b06158806d07950ac608586790066001c0a6814f0102008c73c8a970ed60ac416043cb827a2892168c3b50f550b0654f8e05162d0ac653782f305f20b0423b839b15620b4451282b90e7102d6268801101020bf417980b507ae0952085c0110102010408583ca8497037c040422981ae0952085c011010200cc003843b08621344158810b07362ad4125410b80aa13440218041008a009400880070de611e4114810b13ee01dc23a863b0c7208746c586ab1d5209e41da8e6b142d042e022847900aa010c01286f3000e01dc31d86391b161aac13c810b163e0d7c52b8afb076a11d410e8e6a8217010c379800708da129c0d98a63048202d600b84a905d614142c384910ade042c2a180b50a890ac60a082b086bb163431742b18066004404082b1000e010433b84d1002210ec218839b156a0d741ec42b180660044040804114d5092e06f83d88453280c0a18aeb157900ce03880070e3200cc1bf8d79074e00cc38c800706fe35e4560838515b500ce01982b114fe015438c8aa304522b0401686f3000e05240a7849b002201a412589df00ee296c31d86390466362c35580b916a60ed46f3449b80661c640a6814f0936296c0bc80430045126e38c82b1006629fc379805504522b0401680770c7636946c584a704960d840c3804101f2283a158c0330e3219e4020882e849708a456084a7005a1bcc0a4814f00ee11d431d821d1b160ac405c4229800e025e25980450c9100ce38c8071000e05240a78033012e0094016802b0efe02e411987e2812f00cc38c80970452165c33c8045157108a638c80970de608a433c80450082010c54b8ac90af6092a114c033012e1544379814d029e08a4369809515c62a6c53b849b061108a61148a968aa31bcc027806f00d22a6c2ad8a76812f025c01985510b2f29dc02a8a9b0de60f5c2adc9d71d8a1a122a8c09706ae00cc379822915350c2602a86ac845301c457184c10af629dc02a855a812f1c6433c80410b2e00ce38c86f30d321d0c0228041008600cc04b858504520f5c12583091bc21eb2184c0110d7638ac03b8053028227d431a86768497293c501849b1592130427382498d6a369430442298b0a011402180410de6001c1248a4f1406274c24d805100ee18ec7158da50d76061c2738297098613045668ad104522b22124c58500860104379824902961a5c6c586410d6a01dc64f805100a6130c4e289ed058a383a124c5850de6092435a84ec849312641b086f31b4a092435d8e2b00ee01444e487df1385092637984ec845314142cd84b11be1025e38c86990e86011402180410de6292c54b8ecf13fe037c4e7805100ee18ec6c58da50fbe0d82019c7190e86010400886990de600cc03b805500a627ec5108635049500ce38c87430086010402280170d32025c3798e2b0d761d941148055006508a671586bb0c76362c379800714de29cc38f89fb0b0a141426b8151193e2a2c26184b1151e166c248403389361bcc31d8da5030e19bc1848e2b0d7618e435580330aa22eac2bc820f045209223b2ca4f1496291c24c8585098a139a3a1c6990e321bcc003814d029e19e43a183b5078620f442180770c7618e46c586ab0faa374c5278a7302f21a1401180690ec9210e0a6814f009e01540118179148d20f638c86990e8619e4379883d000e0f0c1da86f30c7638ac6c586bb0faa374c0198a728e8719e434c87190de605240a780b9043a1d0c33786611c5620f603b805500a2037c4e54743800e053c0a480b90466087433c86f31496291c2c28055098a0f7403b8a630c7238ac35586bb0d0a327c41e46998e3201c40038025005a00ac33c86990e8520f61eb87648e871d0c52747df81f2061a3eac3b507862a6c6e98a968ed305240a787688f57087405c477f87862ae23b2c149029e274c3b289c88ed3))) (q (q (ReplayFast.packedGroup 6 0x141451447198e3224a443b851b12951c6643985170e3121ce4928872949f0c6c181495b89e2256a525c4b50a85183619f845d1496159430641a9868a178c0a58d7f1b1a14bc0d44a4b88ba12442e485690c19291e14382c894770fbc2d24a378682036c7174a338bca0a2418146958b521a52516c17902f6080a514c47d0add289627a859494430b6447f482f867e20ba50ec4d10921285e0dc825e834708d425a81a28dd70a14181456d8ada1baa0d1c03d03451e1e07c8786942712bc11c4a0f80962fa2505c33506a5281e25585b88b6308ec11b80431b6d16b62d884710b59089e1828226940713d410549fb862e1c7c16f49f79b9226aa4fac3171c4a27c61538047054927b601d820093d30cc40ac49e78662056a4f1c03f0799277e4d5803d0545210e4218910930f1d0c47f4809930e20ca400c80111b20b5c40449db83c22d92492c51d1249275e23080db13a70eac2b683d8939f12bc25582a89397045408887ca8bb7122c24285da8a8b12c42a249c9842e36aa4d5c2a3135606824e2c5e71cbd270e2b3856b092126fe090811b00451b4e2f286d289b3010402182a88397096c12a84d9039526ee27a85928fbf0fb421e40ff862a03fc3ef49b79ade26ce182834c935f0f641d88c408c0b26ac30282a28ce30cc432886e50ce126ae15184b9054d269e1398d9c934701b4097469984fe1a6238fc2a5096a1c7a4cfc2a5054e011c4cdc0ed0205265e29b82de932b00740814125824a258a367c45b02c90cbe2a9832f0d9e19224c8c4db0bad25fe0f68cc48c2f0ce430b87aa8d8315944bf42c18d821ada14dc2f7053608da0d4c2c1197e06a23f8c7f111fd1b6636c8352931f2dbc66481d51939217e189819710bd261e16b88e8930711742f885f30aca17224bfc5691c4925ee2e0810d1c1125ae269820a92cf0cc46cb8dba92c709fc163495f92ba07cc4bc49078626241a4aec96903ee2a924adc4ef0921256653881df12d1255617b8234907f20fc5b24907833212ac15248e582060a8a195c4cf0bad0466198832b0232365a431cc7702762e3a42fc03904690a5e0cc829690b717942484857868235da421c41d126d02de05b8ea6907f2d640eb8b9090030b7416a8800907b0a0407482a2905f174430647f185ba20ca3f1c18b04711f7e0c882a28fab14442f5822703020a923d5c5610f551ee629b8d8c811b0bbc17b808c8ce311d433881588f6f117c2b180db1d051c4e0bf87128f5b179c10a83028f5711742f8477f829a0a046bb476b99ae0acc63a476980d607223b2c0fd01fe008a3a1c2d511d11ce6282823685330c4c17b829904691cae17b82e905491ca647281130f6d1c9e14185a48b5f16bc0a8471f854a0a9c02381a08e33146443147138502008a2e4c5cf0b911bbe1d683af04351bae1a18d988da70a0c18146cd860635fc10a84908127024c10d46c5832e08e22e4c5c909211a6619e83028563062c15882a28d2f08542874687842e0b42342c2111ae51a0625181a1007a0ea233bc45707b1094e0f382528cdf1314362466387062e72324c32f1ac10fd61d583f4836713040d9463b892e0e8231cc313189118d60328e628c5f01645a9432b86561a022fdc4531d05165e1c48e5c82a300d40a8455b80922fb22acc1dd195110c622f84308aa312dc12444a380962f8a24dc06f1c8911e619886510dca11d40ac85c1021a104223ac3310bf511ce0dc8e068877115419f85f288630d0406d816487eb371c1e3408d850202321e5c9ad135610f21d3c12517d50dae089815886bb0eac2a083c885a30cec33142c188c20d142f942b185ee0b9c0c58236811b095c12d808d180d0a5e18986eb054909de189818b0dd63122139c0491a1d093e1df843c849301241b741b3892a3ada0d5c4ad1bb9042e02f89e8816b044c08a87b8809f3a2c0d9402b856606aa012c00708760bf40a6843105e6053c015802508e60dac4b38973009e25644b782491cf225ac1c0824f12c6095412180b504e61c9c085802284e700ac012847304920dac0038e7905e6013c17e824f04aa259c4ac8963048602d4702896b12e605340a7895b07ea1cac1ba8022816b10ec21880b507b1093e012802b08e625cc4b7824906d6001c73c896b07021bcc33c82b10082257c646895a84930094015847312e625bc4bb838d12ce1614027895906d61bcc0038149029e092433c896304862ecc654896b0cd20f0c33d80b9043a09ca124c97312de25dc1c6836b008a0ea4160413389320e1c356404f805611cc127402588e600ac379804f06fe0e544b5839b12ee04cc33c836b0082256c021895f12ce00944bf82491bc10096015836b0de6013c099867901560534037817b1ab2001c1bf839512d60e6c4bb8499004a01044ad804312be09dc4c184b10a0a1bbc2a34133872a25ac1cd89770932259c4b7858506fe258c2628bb3193e256435986ab07ae01a44b184c506fe259c0a6814b12fe1ab4122805b03620dc44ae82af0265013e015836b01be00ac0038297009e25da14bc02b06d6001c6bc83a700560dac003829712ee037c02742978056001c1b5896f1af225ac4b386f30b0a0a5c33c896301be2ecc4ac42978932004414b86b51bc2139c4bf84c3192a100c4c342c186d60bac17c80410086256c151895f04163a5a14bcda51b16126401280410086) (ReplayFast.packedGroup 6 0x18bc0d78df7097e0abc4f78b1089d307fc0fc81ad154a327c0e7810b0d562a042f382ff08720c0421782f502f20f5c12b8b0d099209140d884e9056a168458844e9961a2b0c57a8aa5096a12e45848b0f07e615dc2c7889a84f3016c1598279035e09d66538b0c835b042c35581f9039e13a436386b51b1606b413a84c50ab219ec65289c714621a3c52085e708720c04217817909b6168465484b5097228ac51c8a3f0d6228ba33dc559098a19ec4e38eaf14821a3e15a81b1048a0f5c51e467b898a329213ac1ad03f2288c17d82f5058e073c08584e91ce20bfc34784db09ae2a4412b8a89056e19ec1ce8881048e09d2347ca2700c6179c2f28179092212e4546868f15220adc2cc85c507f20fec1be839d14f9289e2618a910d1f3abc33dc13f14f906b60e781f9021613a436386b51b1606b425f84c5144d06b60e781f9021613a435585e50bc606b433d85591c820abc34784db13df103c2ef468f839e042c3558df701c227ba33dc1f9039e042c27486c70d6a362c17a82fb0cf60b2451384d7087210bc34783d8944f07e401e85e70bca05e4654849114ea12e40c98a8d02a217744fe467b8bce10e4180842f02f2136c75785a1195229f425a84b914ea29e454286b1151906b60d68083047d09d607089cc835b038451381cf03f2042c27486c70d6e19ec35581ad04ea156415a89ee84eb29e40e7858505aa09d20d6c1ad0bce17940bc89cd048e2a2426b8ca9092229d425a8009150a0edc53c4a2785f60bd40fc82c901062372347c3791c3913a635582f505f629c42628c47144e13a435a8d8b0d1e0b245598df700b2274465f8cd3880a387265fcaa1197e2a64662c4bb1bb932fe000803d0c9638f45008aaf05421772347c4e90d6a362c2f38439060210bc0bc8eaf1542136c2d08ca9096a12e454c8a9d15521ac4557410b83f207fc0e786b302162a9453884e9898a13b42748499153232a454e857909ae2ab2085c6b30d1e07e40e786c7021532a62f385e502f212ec24846b1893a0fcc1db835a821707fc0fc85e708720c042178179193e2b0c0858b110b423abc24984b509722bd45848b0f07e60d6c1db8adc821707fc0fc8c9f15860d5454081cf0bce179417a82fb02f2170426582b5059222142488493096a12e45848b0f02a2166450886b1161a042c653c24307ae2782085ca81056a132c03181cf036219ac32385c507f23254085839d146a04fc57a46b1848a140c358488595020ad417f82f509ae095c586824511020ddc1ce888515ea0fec0a28a350216284264fca810bce0bfc21c85e5060210bc17a82fb02f212ec1cc85a109222c4416484d7056a095c586824511011b1e2f385e502f2323425d849109ae1b1a646c5e70bca05e46468491097e135c64f8db91595327e24c84e8991b12d425c8c7d098a2a1454685810dcd31f635387a5163531562c28ae88d8f36e46538ae487d30edc24f86c707d131461108dd4809f01640ee8243009d2ede1108bb69893131427445af852a16ba027c4c5009d311602f8e98988304ec6364c0785220a4c6224c03827e2d325f7c1d319911b0e02a81db00ed19fe1de80310d8619fa2d6c03707e60a4c2d6808a90d721ac28e891a885710ac2354bed9a6e352c1f98d1c97d70c2c177835297d302541498d5097c701840e446d9861a1b6232fc16d020516b632f85ac97b709bc4d9408d8506270c0464bcf8622186c3dc4bb38a5a3a025d7c43f088620a24e4c0d9139128ee1448a3a85fb0bf4012851105d608ea5d5c31318f91ffe08687fe819301940644a9b83d207446694a33829a28ca53dca7b15350a5e2558296932b265405c44d989b202e25cec45f01aa3a0a5c9cb7307062e12543ca8317de300c1228bf295072a1c5418cc296af07cc0f881e516ad2d8e17282ca96b70c8c1b54b53955613f2590c42f08720f6258fc4df09212c7633b837c962f110421f8818962711f41be4b0b862e0b7a177c2ef05ca0a924afc179162525764af895c958b2b145854ac98716346234cc14b0d31257e0f8895e951f2b245474b1382fa08da585cb6b03d6325a583c4b50a952c0e110821f179d2bae0f28aea95f704ec62f4af7954e163a575cb6903be3302573c13b18dd2b8e25584af054923e6221843f11f12b7e6ba89b295ab0c1c182876c85370c4c14d4ad1862e389416f4acd856a200a564c1f303e207645b14ac5958a2d840e88b54958b079c0ed8c8a955705e45554ac18156008a1a5c4b506952ae623e8e54956b008424846cd86261b323c6c443088a10fc3c64ab191e211343be4aab82f60802003cec1000d2a9e25983669547178c13f8c508057016c0154a9b883e205254bc4b70b6d2a4e26084e6951f2a3c66281f716b52a3e0ef81e116d92a2e1be848707e11026204827c8837106c20f890e950f091c1218cda9507093467f4a7f890e11f42db4a7b86e2105a53bcbbf044a325a539cb6b02823082537cc5f16d604d46104417882e29ae20d893294d3062c41e47d1864a0c8c3e84a63865a0daa52fc1c70ad609624e5c65106d62502114c1b904511ca64e5872894b7108c6814a578afe33e23c3c0f50f0d249601d892494ab09346644a298692288651088ce92f703b46d646b182ee1ac40d8494b87d610f22d0c4db0b41249600c810690ef0cec0dc833108e625ec16448739b0a)) (q (ReplayFast.packedGroup 6 0x37843f787e70d660ddc35587eb0b8606c2002c19f043a2aec4f78add09320d540ca810b0bce10e4180842f02f214442018ae9000a2b942818573098206cc35a86b31d4a148454e858f03e61c3431685990b522bb43fb81990b4100164f78add000a160454e4005833e05e42f285e709ae12440cd819913de2b744c98403043a065408584ed0d6a1acc54e8005098a29e433e8241176900165748abb1b1605445048add09320d542f08009136a2b6471e83f3000a0d6c41487f50a261a52004cadd15d22aec24c83550bc22bb42cc85150d4629e40bb8691056a18b400485131009145617a82fb0bba0b2a201c9ef15ba2aec0ca810b0bce10e42f28301085e05e425c8c130a3e16842488a09097e135c572857315da29e424c82f505f60b240f082b511061fec3258971073a2b620cfcabb13de2b7424c85af032a042c17685e105f605e428a89a90e122b841de87e51b161ad42018ae90972304c451819f0a3e207c3ed89df14f21464337897088072aec24c87e51b161ad41de83550b4e06cc57284d70dfa264c20188188dfb178440f890d0dfa07dc1ce89708e13179c2f08b068dfb2aec2f08ad907e6247a28ac9ef15ba042c02181a109722ba423e865b15c22aec24c83550b5e06542f08993103220dc201c5e50bc614542018aec8a2b18ec2cc84c30d6614543ed86fd0a2618b228ac5150a3a1c24316481995d22aec2f08ad907e620643ee851d105126d62f285e30805264e0f98a9c914712e408581a1007a07dc4b8489b83c229c2440c9e113a207744e6485b8bce1784525485395f2196c1e5484f82162c6c32d89bc8fcb00c444046a781c626d2347ca150cb6264a334c2450fcd16be085843906570f1c32d83c4832b0dfc0ca832b0a47042c7104195832a27bc1bf885b0bf22b0a236c9ef02f212ec28f8a810216128c55281db144d0f8e28185730a450cae0ca837f0cd1064e4c0896505fe0bd412b896903ba064a0cac19507060e2c1bf810b1c4225c20cac10b13de0b144bc837f1c41064e12287e4831f1a8c656849a8217042c19581fb031e137c6548193032a25e4162c38515b906561c5868e832725b44518ac2831f0b1454e81790656147c0c98195097212d41f182c5031e07ec0e7885315ba2ba457085dd0b0228242768d8702a10f8e1f182c515750f8e195817914710b161958179058a12e428f42c5831e0cac0fd81cf02f20b1423684df0a3e32a4249819503260f8c2d7857f09ce1ad46c58a41027628aa2d7cac3146a00b41db8053109d0f8e2ee889b09ba16bc2c183e30d3e1aec3538a1c8b5f2a645598aaf0b5e28021f1c3e3076e050450245af8b3216ba44dc5dd113529060168cb088db0cac0bc846d147312ec28f446d88da0b140c781cf148212d40ca8193158e2aa458d8c7d0d6a362c0a8813b142a177451c4a41865605e428fc5e70bca2c7a236c32b03f6179c2f281791612137c52042c5831e0cac0fd85e70bca05e425f8ca908da0b145208b08858b073c19581fb031e12fc654817908da147c16285e70bca130c2cb8a41896a12422cbc00b163613b435a8d8b0b2e04ec57c84dd1471147e2f38439060210bc0bc851f0b0a130c5598aa9096a168228fc32b03f617945528b090afa12d405e8b0c88db11b42c1857f154911b623682c59586130c569813b1456103c162446d88da00b41db8de2831f0cac0fd810b039e179c21c85e502f225e44b484df195212444b68493096a12e40c7819312fa26142c084ed0d6a3a946c58971078a0edc1ad8a410a3e16ac45d4a418bc224bc2d585151089177e2c28579155913762038a40858b17942f184dd058a177a520c5e50bc613742ea4a3d97721ada4c8c5e50bc62642518c971071a25d2201c4030ba928be2bb83dc944f32a426b8b0d043a015455283dd0afa2b7250ec141142127be0bc89ee941b237416a88ec93df12bc4e349d9880e17524e3c5e70bca2872451c3911575221625c88849137051c0a08a0c910b17942f085b6910738cc7334881877a0d7a42dc37f07220e2c2fc8aba90a704ec51746c7827628e2347c38312e119ee09d8a348cd317e44b6432b8216082426881790216082425785e710b50ace2f085e308d21882157c5c315220acc52041ad8bca178c195410b821606b41578eaf09b632a413c42af855e042c1bf842f086a018c3348411192a03845904669855e06b408581f9039e018c01e82ff08720bec21a817901c603846d1802301ce03cc2ac866915a629d454c89a513aa130c0ce466986aa0e0c5178a791352276402d8c4702ee00c404488528ab312ec2ad44e985aa2402157c10b06fe07e417a82fb00be08fc16482af080a334c64a8b20855f042c0d68cc504f309e455f838315b109e61c3838d157509d643c88a304c224020d6c1ff154a07e454081ad04ea03845408a3505660bec17a82c705fe095459085e70bca05e426b8ca909222b7456184b518a62c241db8882835b07fc0fc8a81035a19a470a827901c2278402c80e31d6626c213cc1ff154a07e45408275848a09d20d6c1ff03f22a04085837f047e2c4415a84cb154a073c31781b113c209141eb8b0c821707e40ff81cf05ea0bec08586ab035a2a045528279146a0abc757839d16220b244428e58855f06b40ff81cf02161aac0fc8a81154a09e451a85e50bc613a44f0824300b2) (ReplayFast.packedGroup 6 0x12142a34077856a09140d8405180a20e4403b40c995561c1204ec21f005e0eec0c28dd10dd1013e1118a2e800b001425d804f013a2b646ee814712e10276027888515d200140858a0f05da0bec2d38559054d01560f9889a809f013c00283990a45013e0028ca90976042c2f38439060210bc17a82fb02f2013c4f7851f0b42135c4bc89650592262415a8192809f001465484df000a11b4270895d000a32a408584a3043a12ec02581950bce10e4180842f02f2168426b85df009e29c45448bb5048e273409d8141028e288c4fe8a7d080a0322027c0550d722acc1ee8b24801301540ed8a2e800b05e4027851f092600244f78133000a065404e8ac3154a00b41db835f0b06322204ec179009e147c25c800913de04cc0388005032a15fc04e8a411b161ad40a88aaf12ba1b9a0a8ca411b161ad42bf8e9e813b0014004857f009e042c33e82410266065417682fb153207d45da821d0446269409d80430b7e18140a989f71455013e00489ef026600140ca809d0afe12540a88a9914ea013c02a89d50d5a0f5c5654151800a00240ca813313de02742bf8a411b161ad43378a7103ea323204ecac3154a2a04016849f076e05441af400993de04cc0ca85e70bca05e40048ac7161200b40cf8b1909ae124425c8b1b013a2a1426281e300aa01dc71586bb0f49027600481790bca179c0cf8b1909ae124425c8b1b02662b1c01689ef161200140ca810b013a066c55489e50b0a014403b8e2b0d7618ec2cb419f8012042c17f82f50a9e067c54287150cf9067e0048ac713de2c2424c8133032a01543568aa8801300244f78133000a16bc0ca810b0bca05e432d84b510b61c24295851f09ae067c1dc89b1137226844ce84990611067e0bc84b50a3e27bc099819515860d6c54c8a7500aa1a72004c5af02160bfc17a817900122b1c1ad84b50a9e147c54c819b04ae29d412287e8801327bc09985af032a17940bc802d033e2c2425a885b0e1214ac28f8aa5097e135c5408b0d048a00220cfc133005a01c44f78005033e0ea42d781950932374c6c586b503660f2c42d84030ae22a4a1e5c499036606541e58c4915090f2e0d98133032a05e428f84b9163618ec00584dd0d8d06ce0fb8132833f16bc0ca810b101e066e0cd89ef026605e45528aa903c612d428f8a70833727bc09985af0bca05e40fa81db16122a0442d870909be14aa099c9ef000a16bc08581790336067c099897d12da196c25a885b0806255c28f89690ae213041e58964826704cc1ad84030d4e04cc1ad81b308062be40bc85e50bce2c6426b849109722c6c1f98499000a16bc1dc86db1b161ad41f1858515510f8e0ca84e3098a0f8c5424403800a16bc08585e70bca05e432d84b510b6147c2488571097e135c4dc8aad15120f2e0ee866286b7179c2f28179158e2b2c25a82c189ae1242099c0050b5e06540bc857902662b1c25a87090a3e2a6410e8a7503ba09145da4133898200142bc8195021612640d984e30d6a362c36d82c10cae04cc4278c130d1d0b060858439085e10d44294133832a130400285790932138c35a8d8b0db6042c0bc8e3d00021a9c32d84b50a3e2684099899c8367018c01e810b0341067e0cd80050b5e065408585e705fe179417a817916122b0c4bc865b096a26c428f8491154a0ee454084d7161a095c1228889073a0ddc57a8893082a22420cdc1950336067c0d98ac301c227840718aa5107626c20d9c1b3159600140ca82c114ea2a642bf8495009e0f5c4ea42c1821619f41208a99000a15fc0ca81f3176a088c07189a4836700f408581b302f20b0428f84b9032a042c1ad8aaf164602744f5883b01c626f21adc2c1000a0edc2bf85110b5e0f2c2c7835b15f90f2e0ca810b087210bc21a809d07c60fcc55089dd1076038c1e543e3821619f42b1891a858300141db857f007a14442d781950216179c2f281790582135c24884b907c62a34289840314f9144e5468063073a3a646f489fc87c7018c26283e303ba2abc28981a11541144e3588d8b0a250f8e26283b70afe125451e84e685832a24556858f03ba206a0d9c06303430e74042419f800a16bc085896d076e257440e419b800a066c4b683b70aea153c28885af0216163c4ae881a833700142ba854f0a2216bc0ca810b033e12540d9858f05820edc33f8909073a0f8c06e81a1135a12e40cd89bc87c7206c2a782ff05ea096c33e8897048e2202160c4950aea153c17f82f50582037412d89d50cfa013c53a42c18a220bfc176823b134a0eec11188648367065400285af036612e4160419b83361ac2160c5750a9e144454c858f155e0edc484839d06b62a820d9c0050aea153c28885af032a179c2f2817909222a642c783b706e624220d0c03d0216068410e8495000a065428a89a5077606cc16083e28a2b00f408581a1043a130424a8005032a0edc1f18ea50a271ad4627419f800a15d42888ac3076e067c552440387e624720cfcac30a9e16bc0ca858f12120e7457a819f09722c3c1adc3f31235067e0ca85af1212153c08582f502f2147c3408a811b06091444b419b9b161ad40d941519bda1b0a004c1db00aa38d43614005832a042c2f382ff08721794180842f05ea17842f181790b5e2aec4f78add033e001457084b50a8614ac28f85a1153a12fc26b8a7904ae2bb457281dd048a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3a162c00514a229841c283b7101d07ae00282ff05da08dc3f987d7064e0e140f582211cde29420f5ce6f158d063e0028a4d031e25a454e81eb05890d56555895a858b1fcc1c28e6f153107c60d6800512c20e842aa8984835b00140f281f112c100262f080770bc606b400484f1052b188c0b88620801317842f28291140e06b425684a908fa13fc2c5800915422abc54e818f153225a41f9838f1165002621c80090cfa01bc06b8b1c85230bb417d8ae3035b271c2448b52831f00145268293155d039e00280e714ce0a544fc40e78526286204ec00f00ee0bfc17a809d01ce134c0fe876901c2096c2c584fe81cf01dc04e82f505f6039c0c1c23f0591039e21c842f0bc2178c07386210b161c2a073c5e70bca17842f180e700be02140b8816b0c4604a427784f11569039e0b58e0e813b01dc7268439085e0bd417d809d035a0b1c0fe867d1ad213fa04ec42f086a1044171400f800a0bb417d82c50522003c15180e3000a297455282ff08720bb421785e1086a26c411a8d9f043e21342278766801f0a441628005031e080c0308a2d14ba2a940f2803b000a29740ba82ff0872038407189e11b4626c456e809d0112008c017821f1612039c0748183146a196432e80570c8a003c3748355076a19d45614291858a00140c78203145a297455281e505262c3c07080e313c226c456e809d0a3e12c4584418f858a001452e8aa503ca063c27187f30522284401d89250109138e27182c4831f0b140028a5d00c6138c0c782911d322842271c063000a0bb417d8e990545063e0028a5d154a07942f282f50bc60bec2958ac3031e138c11f84db058e175a271ca8105ea0bec58882c90e35063e17a82fb09362b741c08af5080a063a162c00514ba2a940f282ed05f625e410584e3054a2c3c14987f3058a14ae552800514ba0adc3eb8221043e14aa271c005041625e452e8aa503ca2b74271862f1502182433f8b108c5f1c1c21c842f0a3e19f42588d691612160c40944e3870a138c56142c5858a2b0a304c23f0cf514ae4d88d791611138e2f285e1152d11c6202842487f728c41c8839315b10e860028961044225f2193c52b15c10ade00282ff05da08d46bc84e284af1624439400985fe0bd412b800505da08dc00482b7064e0e8456c838512e90e861c4838112e10c9e1d083fb04420c9c3348a8487f700145248559048a222a1d0c7d910b20c9c2ac42b7800a0bfc176823714ca18ec4c08afd15ca0adc1c787d88013001453a8ac712da2944565822100110c9e0e881e712c90ade0028a6504422c6203bc077131a0adc11f8326856f2cac15b83a100ee00141fd820b0d450fee0028a6d131a07ac54a820715990ade03b898d056e051c58242b787420adc0d68b2a856f11c41d0800505da0bec1fd82a511520ad415b8a95148a134c72c43a18742137c03b898d0276051c5228e5916090e8617a82fb059208fc16343278276291203bc06300ee0c9c23883a1000a29b455b81e505da0bec1fd82a50c1207f43fc46098bca0bd42f182fb05920b1c26789d887f717942f083fa88e3001453685e50bc20a2c1498a0716510e86193800514da2adc0f285e50bc20e841fdc4ab0b6d0e860d68b2b000a0bb417d82a50ff207f454a82b511510c9e03b8eaf165600145368ab703ca0bd417d8327152a080c1648acc864f01dc58a8b2b156e0bd417d84df1cb2291416582b702ba2bc42c28eb111d501de5828077152a0c9c1fd83a1086a126c217841102f6147c0028a6d156e079417682fb03fa12ac5718c45180e1fe21fdc077152a05ec28f83fb03fa12a41f08a5309fd0fee03b8a95064e2c141d0cb15071a2bc2193cb05064e05ec28f8493000a29b455b81e5047e0e840fe881487432cac0028a6d156e079458a83a10d6a36943af86091382394c50d4327827e291203bc07705ea0bec0d382c7132229140d38b05000a29b455b81e5085e10d4595841107f61af410187fe80ef069c0028a6d156e079417a82fb00ee199c3358da50c8e08fc59582c909960ad4193820310050c9e0028a6d0d7a0fe42e28471064e038c4e04077800a29b40f2823f1656132c03b862f164e0f5c4f9467f85ea0bec2e082c91bad019610882d106760c0c239802500ca144433f82368d3b0bdc17482a28d2b07a410f86ae8d23029c560468f8ff20b644064681896a02f233fc05d010119be00a8e0c8cc7166c52346578cae198c5e583b71789198e1dd83bd1a31195e69b8bd507723492325c2110682366a31dcaad03ce2602316c33f0be118161998e68897f0ce425f45f597ea295468a45df866a360a2dfc0ad046916be30985f483df0cc41b541d5907e07540f78cde8b5332640f58b6c8b431b540f281d312fd165e06b82588ae7089410f8cf28ab3001452c8a5107e6299a295c005012a088454e44e385fe138a291caeb012914861858ba08a2b08845dd451386462f6a271c005046d13766968cb8897f0c44309835289430504607449f869205ca24ac26b1365041e0838154890b02bc0aa446d863a0552201c30b1a5d0f8e13f8333058d0f7622a861108d50f2e0f481d119b10d6e19a8dde86131284628430188a211aa0d9c0e117f906c60718238833f087c5ea419b88b210f20cac0e31789064e0a28c36830b038c0a8cbcb012a087c67741338a0a142412d410b88fa) (q (ReplayFast.packedGroup 6 0x113c37a401f803e0c7c0bd817d02f21cfc186834506b5007e18f817902fa0c9c00f82dd06a1007e0bc817d064e0d240bf8aab01060024163801f00ca0c6c1aa435185b20b1c381434b86860c0a1a2c0df04690c9e18c85be863f006c37f800d05ba1c5a04fc02f013e3752187c4cb17c90bfe2448483145a2aac04184f685f714e44af42b982f633246328d170bea0ae439142f9874a363418b85bc85db154c4b34125867a0492164c16b0255089622a822484db0d2413642c786260bfa112c61508d500860a580208307061c344410181aa0e9a010c5e3068a35fa00dc01b1556020c3a2401b801a1c8455580e101c628b40bd817d02fe040439f801b02d6057c12a802105920bea010c48909060dfc27b817b02f21cbc13080210e96107c64b8bbf17e60894541858719f90086203842680370434555801b06fe03840bd817d004205fc09482d103060cfc37d82c704c21cba163c751063e0bb2080c1010e7e05ec16682fa82032aac070817b02fa05fc2e0830f05a20b1c17c85d1063e0cf439f87510df60404397430f8e7e0bee16a873a85db2b7c4f4410184c226dc23a401f864e1cc416c8736801b040400682e5003d045e0bd817917de3272080c00d06661cec169873481cf153c2fa8247048a2fc2006c00d022e008400b816d0202120c24785e10b72039c39a4117801a0bb400fc017004205fc0bc865f0545003600b817d003605fc00f830f06220bec18180250102144405c82df179e003408b817b02f21b5c1028710801b122424184f9001a020c555430f8696045c1a8830f0de2112438e435186960d4408bc17d003605fc08b830286a30d441a5836101c605e41d0851517820e860bc8225044632721a5c34b15561c4418583a086970d4c0be817f06a20c0c0bc817b0dae0d2a1b0c02506c235fa1e2cc8b03ba32ca1d0c2db0e690d8618783558dee113c3a7434b82f605e41008710864f0b4c16a873285ff005c010817f02f2239217dc1490bc20c746bf42f9891205ec247817f058e0b3419f85d4853332bc34442638c4e36320ccc5d104c5036629380d90be210b46c682e90a1d03661728d8c811b17243034067837236ba02ec3350616084414c806705f20bf4151832700b9019e17d833504220c2c6bf8d7700ce023419a830b0532019c11982a904221b4c25880df017b096c05e8254811b35cc0cc80430119019e17d86bf066a35dc108830b1af608d40cb80670e2603640e540678616084411a833505f6372c25a86d31afe270c6fe80670bbd0a6610882fb06160cd417f829905fa0c0a193c06900de095217fc33505f601043bf8e4283db2d5c2d481ed03ee2d3a17dc33506160d4c0b88439085e17842f18d690c41086610c8bb285eb01f407242c580f20392160c4ab1b2107ae0f585f2856f17342e38490816f150405b429584220a52159c2111b320a5612a8d7d0d0208d2148c3170a4909e622a85f303d617c211bc5690aca1242103c22d04620c0a045c08b0b32196473885c483e3128c1a583cc83d713546e18d8c831f141416041878662194437289e70bfa02ec2a785fa82ab357415a8cdc823311741d8856507b1025e022809701bb0dbc04ec4b705bd01de071815480130024018807680ab00fc1b4403188d238da004c00900aa05ec28f84b70232001417d82ed054a00c445a80e7009210d424d842f0bba1042018c00900aa05ec28f84b7000a0bec17682a50062046445a823f02f6147c25b809d027e0a4c51f409d800a07aa018c00514b2002408c805502f60bb417d851f096e0a9404e88b48013046402a8009000a037452680310b0a0252018c005149a07cc528817b0a3e13b435a8d8b030e00b4018896101c626620c3c00514a2124c1b0855909622984658809481bb046400484e1000a07b406e820b1029037600481ed00aa05ec28f8493023201dc2f085e3031e081c01b80dd030e369435a84ed0ae20a5206ec00903da046402a817b0a3e13840c7820700ee001414581f1097a2abc11b84ed122a1ad42c48da5164211bc06e89bc846f31545574207800a0bfc1768acf153212c41038221046e21720c7c00505da0bec2d38293054a22d208cc00904f2002402a81190b4e001417d82ed054a05ec0c78a59013a147c2598af915420adc110884a831f0e3408c85a7000a0bec17682a502f6147c2598327012a063c15b884a840f12dc2588ac6823304641c6817b0a3e2ba425b827882332bfc13c817b096e147a02ac00902320fec004805509c2001408c820710290466002800909c2080c02a82ed05f60464148805f188a0a8c042803f04f2201c16c87f28523002417a82fb058e0014270820300aa10bc2f18435132210441488839100620c42e18b01071a2bb208cc00500121384101805505da0bec0b4811900be311404282a303e200fc07382790fe5046600284e10406015421782f50bc60bec21a82c71322104441888390f52046440142af88fa0db2148c5e3102e0bd417d82c70ff610bc21a8411055e20420f8c5e10a9907ae09f8a1e831f02741c683a0813b0a4c57f400f801e027442285171091027628e85191171003e45e884d0a36234a004c00f00ee00142f382ff0872179417685e1013a0a4450380090566163411b8355031e06b40f881eb01ce395c1e282c5012a0e861498ae8858b0b1440a83850526) (ReplayFast.packedGroup 6 0x57c13c8d2e8b771a3c16d85ba8c27005c00f460d81ae0032304c44d0edd181e03581288b43380460a43a182be1c9a0fbcda103ed07862c185a080570784015428f8cf20a3a033c33b00cd07fe0ff83a08bfb0b5446e45f5819a007a2f9c31702be1492284c44d123909ee2f086271ad6097425885470916142413d4321864217c613089b2879703dc456430d84f211b20fbce01031d049e186827f07961eb46fc812703ee39a22efc03d00761a7442f41d783ae0252294c02309a614a22c0c5811a9d039e07385f48bbb11143d141d79536075a2e9cc3718ea04d45c141d79982075c67845cd842a1ce22e4c1451679066e2f1819a8883110421f891c8b8f12a450945c388b220ba2dfc3eb049d140624085008b73084c6d1427187d609c22a8c15d0aa10fee2bb8d38823f047c1fd45518aa2134410442718b9609c22a8c2090aa208021e2c3c5192e330c0eb8cfa8b5f14140d843f787ee34021a2ca73028e0d122d4c47d190d169e5b5813f168915ee2bd8cf48b4b28cc00f457b8b4235042bd8d488b4315dc2c08d428ae7141c33b456f984204dc62f4569828230da2b2c23b096a08d207dc87f113a03ec3b7455d87260e1c5b845599c1e3722158c3130561155e16183468aab111421f877a87ef30841fb8ce68aa312bc27b4531879e0f52295c14d0fbd14a610a823a8697178c108834a8a3b0a246f544078a3a101c46d451d880e1472293c127023e007a28fc18b1ae5147616c88a883ef174c2e586d083bf07dc0ef4515986e04dc63a410787da041a287c215047913b6497891706b224ea271c2110469045e08b8c9089bb1a7462582a887e7062c6bd82390bd61caa198c48107e5056619881c102b103be077825489ab03c44d144d38a7e14bc01144bd882e296a25bc183069907de0fb89da886b16642ab86c9086911ee2f28db088b7116c64a4435886a11ea248c4350c61123e7538d0f1b39123619f86150f5512262268922825f0c941348d710c9103be077806b025d120e13f887688df0df422dc01907e105ee1f5872681b3157406c416588b605ec0b244399c2e19da19cc0af06723a9a21ac435087e1d2204bc31d012e11b4024855106de12cc1b04435886a1d321b4c1830a250bce1b4836700222c4a175c2f305d6032221ac16f0df211243a4442f885e1a9432781ee885f044c1fe43cb861637d21e2c3cb0789077e5c881df19bd109e7258dac883f14b4011440785a60b54458435580d21af217dcb0305f50d4646789370b5625321a7c1d31bed0d160a28b3883f307e41a842b38962141c011400d801a0aca19bc00d069d07ae00681ea86530034194408d801a023211bc00d046d0ade00682b6831f00340c740c9801a032217fc00d0d210afe00689c6857300345684279801a1d92129c00d137d08ae006860c83cf00344e141db801a1b020d8c00d04a505fe006827882fb00342e4417b801a38a20bcc00d0a61058e006852882bf0034712405b801a3562011c00d0921007e00680228037016c72d400d8912120c0bd801b02f216840e7801f09f2163400d817d02f20b7416d873f0e6a35cc006411783ce2d92032c1db16b1007e00d817b02f2007c0ec81e51921008609c81431689007e08b801b84560bfc15f801f0e22006c246848902fa123c0bf8173029628dc0d8833700ca0c6c1a28021067a057c0b1856f0bae0ae219bc2ff06a906c615f82ff02e60cdc0d88628866f052c15f8711003605f40bf8065066e0d120d8c711003605ec0bc8203040216340d8422b8e2205ec0bc822b080d0bfe388801b02fa05e419342bf8e22006c15f806505fd007e388801b043a007a203c17d02f23a2400642bf82de0d5204fc089013d078e65c84dd1a8e0e2c5c141d583aa20fc64881e319790566372865102b2338423a42bb857e0aec181402b892e00aa1fdc2851bd50fce2458546874312bc268839f09f90a3e037828e86130c24110862a86c30c7416f435b802a00440974351807a32ea14cc32305322f6a1a7c14d1ab20bf2194c9bf08610ace19d821104aa07142f0831b056635640a686ea85670c6c2f0833b04220bf46d882b2816f2c5c5d7843f088a0c8c3b0831d015e121405b87dd06520b7c4cb882517b61a24328836b10420ce61b889a686530c8c21f84450ec22ebc05b87dd067214dc2f5882517b61a2432886e502b60ca41b580bb0ffa20840da882b1b76153c5f04339887e11143b0831f815e3a9a17dc5731779081e0028206858f052c42b4229867608a20d6c1ad12b10a3e002828e81b3183c06c4297866636ba129c457135d005e00b89f4805f00bc129428789520a5a0d4c31b035109e619f898283d70c4419c81ea84e30a1c2d241eb8c2607ac2d742658c1e1ee2064c61104f1019618d82fa803f0c7c246848902f605f40bf8179003e0194186895f046a144401280c904ca14e41a2856f069e1cbc06f80e781ce30241218ce284cb0c340be8179046a02b41aa40c982fa05fc2f183390605019618f806512be0c6c18c835480cb007c18f817d02f2019406482e5046a0b1c071827104d20994555870e84e31cb41388aab0e010326288802502fa05fc06483458bc2293a163c539019305e40be832706a9019600f831f00ca03243a0844f015a1bd2064c7250a721cf413380e30191019618f817d02f208d418d83190e82))) (q (q (ReplayFast.packedGroup 6 0x89e113843f1265089e18a8237088108665e78440842b0c7411b420f887e2272106c141027630420f7cb4d026e2d0a0e1c43f1159070623184290836340a0dfc43f108d06a60b38126834b15041154179888610fc4634127888a10fc3c5410382060496092855d0c1d04961c0838d071e2dd2081cb9316f502b603f807b003d004e0098077015902ce0598145028e2d02059cc3902822e22056c0ad02d202ca010ca6f0042302c09e8b38816702cc3f840fd81521b12059c1790166004c05681a9130e062c0a5831b0bc209fc19e86990f5a18e40af81c1024a026c70982028167004c0568179130e059c0a5833d08e6069431340ad802605e405680fd0166049c40440b38636062c1a98beb0db20bc42d98d7b0166134a07ec013015a049c0bc880902da0c6c0c583f309ba02a407e8281020503f61f9818b0c722eac2d985b5042a008c059c0e312d63532056c1271002004c0bc81bf02e6062c056846d016635ac12e80fd064e14bc0af8df900f2070a0dfc1bf02e5070e0e18d4c837f004c0bc80ad07e500be252802e824f06fc25f87cf02f2004c18d820d02da148410782270b6a17ac30d82190bc21e6413681971826049c41988a104ce2522093c3331292253c49b81ef01ee25044ff811f024d09b6009823901c611240f68822844f09fc20189f11b92040c1f1860500320f82107c27f06962eac2d88638841b178400686bf019e0cda0dfc1bf02e5069629c81a50a3d06fe0bc8013037e1fc20d2c21505e214e43f1818b01520ac43958dc902be07044b1417984da288204bc0d703ce096203bc0b106b9004e106801300ee14dc18f8798811f1a2424a407790ea09b403b8167044d01de47f898702e601dc0478013114218bc046c5630b2d01de04681730026023c12e8d6b0b6605e43f88317038213bc1018209034a01da046c2270026023c04687d10be21a2c33987f1012e0524130820f011e09fc18280130bc209ec1b085b50b660a5c04184f5075208242c7842307aa142c6f84297908610a46738cef19fa0edc493427b862e1f52131c4570a560bfa047c013011e2f3c14b826305a609ec474429782da023e13d829705b209ec0474297914e22ba13dc013062228820c0c0d708ae060210cc27f15c613e431984cf052d076e1a0814b08be10c41d5821903b5004e009816d0f320836224893683df07bc354820c84db05b41134263916e11343b94227844e249a009c01311fd097e0898966846f0ce424241018bc2052418e80af090a11741d58427078d023e16988d880272524009808f020106061d58be1087a0fac0f3410184da112416a88e0811f08dc0c08927011e035606983a708be10c41d583d90242046c17f8c95139236741b28328811f08dc0c08927011e0cf406a845f190a0eac1ec812102360bfc0fb8ea6811f08dc23081810026249c0a58a29062e2a8c2f0814b0dde09fc18b833d01aa321408083d90236393c0478d9d1be60a9a11bc013093d08ae18b8262820f0eac0834219881610f20edc45f03b508364a786491141076e0a583ab01aa32140e2c4d50879041e2958be103ee0dec083417b8b6605ea08cc4590bc20eac741852b02320dec17f83c907ea08dc15b83eb086e066a0ccc45d01ae274a086c2190045041e17f8ea6802721d4009810702ce1f3c18e81670fa22f6c3448651090a0dac08683390e5227a44a1410d863a121419c831d02ce1f445ed86890ca20dac37280af090a0c144a1820d08ea36ec4f489e70b82153c08680bb1392097c50b81c5105a09e416d88ca820f060408381670f85041e009818112560c9418283490a260b54097868911be2254328836b04f62482009c74303b619fc0cc831d0cf619fc2e88459015e05242f0801315461bbc21e83eb020d004e33f85d10b86116418e867b015e0cfc0a485e1002611ec083c3f50455004e0a486ef0a1a10f410d8013020d19fe191851313961a2233dc181124d18c629e82b884db0b543bb4227889a1e620c0c181089a1e640edc1670f9d06061a48987129221d40c082270692189c16c8323076a11345ed86890ca20dac0ed827b0f31076e19d88cb0f220c5c13f81da844f0d24313832310ea0c145ed86890ca20dac10683710852210c11383db1a7d089e489812f1119083633d889e83b705244e28630830325241368875063a052416c83230a3609bc5ed86890d161944339836b119e2a8c1068227030225042e181db0e5519ee4a1812f127d02f617b828301790346068801e8cef17ac38f4213842614d2064c317019110ee1aa83d882fb05f421d46758b6605e22d8c21502bd0a6e14d85b08cd70c6c29f84ab05bd183e68d8d3507122df22afc307025d0d2e0c581c11a9a080c07184cf013635ea18ccced17820ee467c40d982920c641a5408d8c1e03642f9847d0abe02322e7c0411329045608a81130f6911ce18d827f0f5a11ca186c2d90ee902ce009801101660c32239c27f067e18e40af85cf038236ba0dfc0ad031635ec34e821304f201e40df8d4c81ff09fc07f825308e519a61dd8b308ccf181414b866f00d6380c4d5465f80f60392188c61b06222e8232ec32506461f1a327c783089e24ba323c32517b5191619d8df48c770c943e9427b8676052406b8199001a09ea318cd6b021617ca317c5e102920c7419d827f0606085c4e281c7038a) (ReplayFast.packedGroup 6 0x52e01488fe829300a4460413380521dca098c0290f3104ae01483e4824f00a41ef412580522522091c029122104662808d80820f041408f842481a3174406841039b82012424740238bca179c011410185ca2f9a07fc3d107a903be0588ea6816f040c05b80ef0c1e0e1469140ef87222b2206cc4530879035643585190a2e2182067c33107e102be2ce83f08053049c067802902f2036422081670202033c01480af064a035421f87b111862f6c34482150ca22d6c45f40d58882035407f80cf005206fa057c0af01dd04060b680cf0052070a06dc3ab1ce5033e0b680ce81ab06a406a825d01aa07ac06d816d05b2089a06ac20f0886111406c80d502020464091878d088202bc08380bb02b5048e21f87848233044c176811881ab0354080c10101b205b40f584410246049409582d902620854469413183d61104134812f05c20cbc21f80bb020e231a095c2d9087e22fa092c16d02461104092821511f1049621f88f28247048c16c8113087e259c2a988c2824702bc531843f0caa1bb4136410183d605b4057810105b203ba080c0af087e23ea06ac5dd015f036405740d18a4e1042057c123024a07ac08080d508c618a4222844101a20b543ba80af07ea05fc22188aa820307ac222844101a204043ba412581a203540f588b081a30b6406880d50aa90346068844102920c74057848508820a2c6ce897b05a5034609280d501a1049616c844701aa23da091c1990881035625f844501aa05b4223878a81ab111406a405f80be04aa060c0e1018104861bd8262823b0b9c5b1411b8796043607a80f90ef503fe0588541063635f2077c43f1191036e21f87b081b30364014843f118903662218445019e086406ac16d0f41034616c8902819f10fc16c88f68197028406840bd85ee0a6a05bc4130249029620d8842814702a418f40a1814a084a001c0a300060282053c2fb0129025e04b8a7704462eda04bccb5033e33f2047c6890a2501ae0fb80c680bb112c3c1402980d6023c2f181eb06861dfc220802901b20c4c10880b1014e0c7c11d8565012e007a014c1eb00d6118c02e8028811f1104035831303d608445d8844308c607ac035844104f601740d2406b8882110c035808f087e24f4132893a811f02f4065806b03d6049c18a82b7087e0c8c49d886d132e0a7416a88e30676120c338808f016d02f605e82a6805300a40b940cb8052099a05ec16d052e01ae220806b01aa105c231802903d6029c05e8173062a121413c80cf015e032c06782c481ab07ac0538463005202f40b98315090a0dec13c40cb88c6197c21481c109fe355c0f9843f104d02f60f5806b0239029e10b80cb075e029c6d14097819e02f2035c1eb0332036c01481eb08c6189c310830b066a05b406b806b01fe297c11481b900ce258c74681911b9234ba035c0d701aa17640358097090e122c0774097812e079c0de810c80d71a8c03540ff84fe0c2c4fd85b301fe17540e383e30cde27da07fc27f0616199a077c15f0506267c1d040db83d60664231816503d6188406a8181029a0dec17f808081ab11f423f863080d7096412a856b0ace0bdc03540d3841a07ba062c2f705d227c2035c677057100a622080290f6e07aa014c1eb01b607ac0358029018a1a1c07f40c5888205a406a83f9082e118c21181eb08620584582814b07560712014c1eb086207ac0358169018a04c401440c583720b44090811b042e064400f402982d203541fc84630846105c0f5806b06820d6c6e48c3d01a60ba40dd825b08c6108c20b8c05039e055c1208c95018a0dfc0418e15171e18f4014828c81a705a406a83f9082e118c2118b0503d60d04077814b060611040b480d507f2105c23184230bb2357460284bd03d601ac0e78157173a09441878cdc80d7059c0f580d303d610c422081b703d60d040aa813305d2095403581cb02360bfc18880e504a6278c0f8803b02460aa2099c1b702d203541fc81eb02aa0d040a584630846105c0998b0504fe048408d864505fe085c072825313c607c401d8123055506de06a83f903d60d042f08317086206dc07782c7026506de21883170bc20d040a5827f0242191408d8a5f138a085c3094169888207ac231816913ae189a0c8c19113da1a720b2c5e30bc21882099c35b13ee03be17b80ee81ab05a406a411d8616282a06ac44103d61edc22081db023a07ac09984630c5229ac58280d482ab034c1a0814b04220c4c32580b10da60a52099c1db023a35b2091c1330a890476231862903d6034c1a081570482110436783a70246047417f831102ca101417a840f0d46055420d8a7b06ee0d9405681df1b2a0f320aacc0517ae357466e8155011201642658e19036d0c7e10883131d99076e22085e103d6035606a81da8623085c64742db89422d2a169c5e308ba3a8a15bc31509090a9e21f88f684db23d432488fa844f10fc3dd41eb8352099c0f5820f07f2105c196811306d6194c31b83fc83d7089c0f5844502da1e4a0f5c26d044e07ac0b68441052f2f3c3c641eb841e07ac220816d02b602ec083878c82b70cb40ad8655088a10fc376878f1b8a1e2213dc43f127507ae0b6845703d61e32136c1a904cf10fc3e44265862e099212ec445087e1d5211bc0b104710466222843f0f11041e22b85e10232041a113c1a9044e386a115c0b10fc5)) (q (ReplayFast.packedGroup 6 0xac05480ad01ca01dc0098011010205c42dd819700f606640e58373002d02b6015801302e2177c2dd40a384fa03fc057407b8636178404e800d0022005405b827d01fe2a2a035c0a9014635f410881a309d5016e1ed800c805701ac1b983710026114c06e83dd08d6016c06580e500d6020c05080ad00f60dfc0b582fd02e22f6418d85e1017a0b7c29f80c709a6067c21e8a3b051217641e7860d039203ac51d828902de081c1078213020200ac0f980b28057057c67b8c5d005633020afc57902e6331c0158c62820304040af857d19f604fc630415f9a6a047e09f8c708203355409f8c78817b0bf418d85e10bd608e408080bd097236dc2d986cc81bb016c06580e5073a01ae009816f00b6032c0358dc9014203940f08079003e076c22980dd08d605ac0b883f3080e047c0af406b8142016c06580e503c201e400f801308a6037423583dd02e205bc5ec831b07e604140c5840705be18340358dfa83c3016c0658e1f01c9076e02d80cb01ca018c009845300b6032c07280dd03b611ac1f98084818f031c03183ef003d076e009805b019605bc082807701ca05ac0b880a10b76101c03c801f023e071c16c8449042d071e46288cd0f66071c458418b8bd608e408084b903f216f4331840681bb0c6c009805b019611a46c6853f01ca0bf4050816f0bc210941ea818b020a03720c5c013084a0c6c2348d8d0a5e0de42f940dd80c60f3c12a801e818f01ac0f380c68197038400980cb00b60bf406e831b0bc2062c13e83ed07de076c1d4837308d2134c6c641db801a109405b418b89a2016c2e380cb05fa0c6c2f0852907de09f20afc78b0f26052c0e3875a823303c413e40f3826e04fc09d8b3e81d7080c15285ba81671fb410a880c80b703cc009831b00b6363416f80dd17b2038c23480eb06e60ea46d980b302be062c1d885cd0d2d02ce1ba83370cd6004c18d82df08a605c45ec85bd1b9e0f3c13180b3068a15f42bb82ad1866050c5bf40f380260c6c02d8d8d01ba114c050816f0bc2038c075837306ea0cdc00f80ed087a0ec415c810481d7004c5ec800d023219ac12e405b81c603cc009805b0a7e03740508bd902320dd400f80eb046d046600681e104b903ce02d852f0026114c0b781050be60dcc1bc81da80b708cc117811901c603cc02d41e383c60032079c31b0a4a03cc18d8e2305020a8a079c01302d60c6c292845308d614bc26985f30b3a167c07984050b3a167c0798511004a004c0b8831b0bc21094096839b0409016e02d801308a60834235411980262f6406e853f0232016c1ba800d03c2038c12ec469016d078626884f68233004c03b853f0c2217ac1178bd90636006408c825d09a60dcc006842501c6078208cc3710231098e46882d91201097651d8a330b460b0c2ec4119823e046212ac1b10c16147208cc00d01c6037c23480b70232305451d81b0840b0aec10285ba846f004c29f816f17b217ac23483a9033e18e408241e18d7a02da0edc42508d5037603b80dd0a7e0dba0c8cb7b027e2d2206ec31b00ee03720c1c011002a0b220c0c43307da16e400f41638a32145c433414989660e8a07ac0f501ee211a09cc41511ed008e29981630046252a052c5bf02c500a605284290a9a04140c08029187504be0f081da82470d64006c00d1216048c0b7844d0f010036006885d03821f040a48919032204e4476400d824605bc3c08149123206444768307001a223c097891517b208da006c19111da060c06b8917001a17f20c8c1710245052609182550322048c0a4816f0f02109422783dd122d0646226890a8307111c4874149824605240b888ec82930d2409181c1121e1f040a4885d0272246422389170c2206d45064149824605bc0c887810a8208da09cc32302460c1409c881504d612da09cc123076a0d2448582d9141a22d4241888f03060c82099c139174d00a60148149026509560b7878084a716146b142518c320c02124c181049205bc3ba4249889e235211dc8d112a216ac49c4237889e245a0b9cd090af2344a08bcd050aea341a032c117131e074403240d987560362098c17102da04c409ec171002605ca09cc13d028604e4597413d973e04f459642279b7a2bda08cc50102320d9c05b42238992392208dc56f028a04fc605410d823604343b840f991a203d407c409d86ce2a9c04e4001899600020a4c0f70291045e08b8cc8843314f420f414b829605bc3be4217889a23ba109c21305ba20d2109c2131015085616e87630abe20e209acc7b172204d461f421385ba2402107c6010aad076e0ed880c841b0dec1ba842483df1a3415584b3049107ae4838e8683c30b7416b88da83bf0f5454541db85ba0b5440141cb863614bc28741c796b6194c31b8113082a0ff207cc8d101f21e220e2c05b0b8d070e6888a571a1507060b581a881ab035443741bf987e04dc63d41bd85b6051c0a28b368353004c0d44131889e04c20ddc4f5041106de0098628835305cc223815a834b07842bd857d0b0a357a0cfc37309f106661738954832302c41e685f9046d05fe058853b0799022e1c2817e80030ad42cc808b0b8a000436e8ead069d00a60148786802700a4009418180520d420bfc02907d105e6014871882e700a44a64169805224a20b2c029124d058601483e682b700a449b415780521f2a0aac0290f21) (ReplayFast.packedGroup 6 0x195c433408b89fe00046c0402981d601e45bb4013802600a456d80d112dd00a607580c912ed004e0f38972801f0864585400d801a01e407d8cf0801b33940648ce88017105421740078436024c655400189e212ac25484af000e000400584ad18a6003c1d280951a9e2fa4110800d04ee098c46a85171175003e1d28beb0db2353c5f4800e801700040038cf88003004c23480c7002612ac254808b000e12bc25684f109e6025462980290002002c0b38221001b219c43c851710f5002e0f78d368003314c04a808b03fa002c0008d4a8017002c07180a68017219c06a800c800334dc66a80dd027e0004639823f001500a60928029018e13c4279837b0142359c0e28551002a055a014c029024b038c2e34029800e13cc23e8e110055004e0c684f1036e004c00384ad095212ac27884f318a600a40bc8bed02b500a60b68013050e00a2063c1a302e2031c00384af095a12a425584f10c4e188c2f481cf012a34746a585ad038d031e2798e4d095e001c04a84ab09e612b409284a918a6031c0e48d3b052634642768249050e058a0e4c04b1276145c48e40c7895212b40d18c53000e049425584f109e62c2c16f866b0c3a0ba42038229018e072402581db05b223120e4c3fb19dd068e27880130c4104f609e8d1e824b13c409284a90956068c4688b0b02e2188a0d1c4f309e212ac25484ad095e001c0d1809518a60a4c4968d1f077a04f40718bd0834711a409240d5809603520cdc03706c50636279842882cb10046da413d9702043469d408b8c220e92003c4f109e604f40b2892d000e048c49c4007827a13c42798165125a049425684a9000e1b2c00680e308d2068a006c0e30cad001e27984f1095612b409e8165125a06340758125000e34cc2348d28800f13cc27884a9095a12bc09e8165125a06340068125000e022c23b84691881022e09280eb0392073c04581d719422fe455e83090482091c12181e1199a031c1e7849b02ba18442ff819b0c0608ec2058e68800f13cc27884a9095a04f40b2892d031a03ac00380df0cad001e2798355027a13c40b2892d001212b425480df000e03fa0c6cb79024a11a40c68938839333b42348ce682cb12a40b2416980f203e45ca8469170d04f6254813d02cb12b4629413d89e6016c0b2813d02de072209ec13d09e6016c25684a903d6004c629816883d713cc02d84ad095212ac62981c1042a23c4629816f08a624bc00b83a505be184456a846904220ba432e834d02ce14d4344804d05c60fb40f54215895212b462984f300b623c41378867002e24ba108c46901c6059a107c7bd0222235a103c0831405081616c88be83e7061c49a41ef828e2dfa0f5c93108f21f120f3cad701962bca0f0cb891a72032c07c8d551cca349a06bc0d70bf5076e48088550a3623c20ebc0f901d634920e9c48708fa042c17c41cb8892113c49d41c9889e1e0a0e3c4691a6d03d607a876c837b2dec3348b86837734fc69580f901e62e3c6ab80e101c607fc6818c0517ae32dc1dc84a7043e079404f408b971e34fc695808b1ab5069649d844f0f15068e69883bb1791067e4e7862509fa0b940fe8dae82cf059c6738cef01f22daa0ccc0050041065e41e86068323160c129418d8096048c5b9418b89c60b946cc417b97fe03ec5fb417397862f3407d8bca82d719d4148416782ce03ac03c8b6682cf2da40868ce482c310ac228824f154d02ce28180b30992093474a40c181822d3c0b08147192d03060b383710181059e04a8161192e01e40648c93035632620b0c1a908d23272024c021009201aa0afc4a30655055e1f680bc8147028c2e5821882ab135c7084139809623da099c3c503ae032403c8ccf19d20744651412786fe139a08cc37f02c1045e1bf835e80eb0dfc093400d80ea0032086c389001904061c5800c81f70e1c00640f9870a0032079c383001901ce039800c81d70e3c00640dd88320032068c3930019032e1c8800c81930e34006400183a60002063c58b0b4102f622c80d0811700b404540b7810606ea059c059044502be0648012815b02b40aa816b0ead02b60b3816f02ad02a63e6894511fa21c44a3836909121e4a04ec4cb013101e61c0800c809710740064005809612ec1b78005009619e42fc809d09763774072839500de0a3c17f83c300f202a41e98e74815303b4078806a80f301e403dc1a50af601ec08b40a382f6086204ec0050976012c33c85f9013a0e546ee806f04fa033400f80ed00d50276002804b0cf20464025806f0be9026e205840d049d01ee2bd85790afe343203cc58f0bf6049203bc145028e394c59e406b81e606f2029c0ff06f9013603e8079003d006600a8019010900be2d3814715f500ae0c8814715cd008605b83a90019005e2f0802b002a02a400880810042005c03e80e50026114c0c682390bd6028c23540218042004c01580a9002e0c6c026807702d6063411c809d06e206640f78171038e0b6409c88fc8043004c01580a9002e0c6c2928469009a012403e807702d6063411c84e3013a0dc4337802106fe06640f7817102de2f6401780f9021a09a407d402f967e04cc61d8c0f182e014c017404d802600ac05480170636063411a807d02de01343958104802f005c00981710b7600ac008831b00d6391c00980a902e22f640cb8235033204bc0f5809a802f)))) (q (q (ReplayFast.packedGroup 6 0x88c015401982ae137c037800703f200dc0fe802909f60b3c00c8039007607144e7809701ea30ba01bc1f909362b5c56c803718de102c06c80e3012a33bc69a81e91a32129c0b98151013e195c0248046806f02546778d3503d23464253803702ea015c071818502e6375404486590cc2124474e810e804f009c07980f900ce01f466c803d03f232cc0f2806d01c62f4a03ec4d1000e0002036c4a7043e08ca033c00700422d84030c4df0001009e05d8ccd004e03945b9813b028231a47298c26804f137c24d8ce7000e07e465080271a461614030815d01c636745e2892d0d2a195c12380490216349c0da8e0080c3339c691858503f2328412086950329009e0fc8157000e07f401484fb059e006401380390b8e0f3432b80971d72309a014c0611d41001e00380e300cd001e036802902ae134400386bd1c22394403540338c5600ca036c029044a01b40ed818d0b1a314a039c02318a501b60bf81ef01be126c0e481e118a6079c04680c704ad019e014822500ce039400382e280cf00a40038354809f04fc633403d843203cc67340298042018c01481c9018e038c04080e102ae04c4004804f0092163c74883cf192a10f4295840b004e02fc0498657007a060408d8867018a2ac2027c1c9018e02fc023cd571a5603cc69f40298042038c6ce400780ce012410b80bf000e07fc0718092800f01b40e7821700ce02fc004858b0092001c0ed802900fa02440278a8701be01a41258093019a0f4413e852b0816007c023806a809f059c2b880c1014e33345b98d2700e602cc0278bf901be2f12060c3f916f633440158683081e34f2053c49d01f225cc5b08b8902ee132405985031666102421a8b8c812334940b48d3680fb01b4278821700ce02fc0c8858b0092001c0ed815703f6024c06f81b107b209c4048815d080e1a1426c406d842e019c05f81910b16012400384d109fa12bc04980e301be01b4351867d0676382c39585ba80db09640538a870fd9001e00380678376085c05f4007842e0b0425581db02ae134402485b7035215342ce841100da070400381ff00fa3724158819f0252007405c809300960302003c58b03b6085c16084ab0b6e167420881c100da06442a681a90916012415f8157000e059c0e081db082201b40ab82b100ce383c0948693003a09f405c80e480cf019c0ab8ab1018a1db42268866818b0984304889881832474226878a817f012c0d240078a9a37242ac82210542394c07e80670402020400382ba81432cc45aa8695170901c603885d3019604d202dc5790b0a33aa029c06900a5012602485eb00b602fc060405b845200c41178063009217ac2588031021603842c480dd036202842cd805b0a9903061148031045d02fe0318a7f06f9016e02d8438817b038c084405b8626177c0428a69003d012611480310092124c23e84b3096a0084031837d0316038c05e805b012a05cc05f818510ce048c43640bf8096003410f886c80b7062c05f804b0d96016c48e40bf831608a4024849308fa12cc25a80310042018c1be80bd0a9217bc0f580e101c6055c0e0813108fe12040bc80090182272405f83cf0a56060a05fc021017e03142eb8439032e101a062c1b90676021412d80c50b7503062a481eb0a220094010806306fa07dc00380bf039a0aec15e8438817f08b409981390182339c10c8cff017e330a09cc22d027203cc1188ccc8273086c69140bd8062008407080e302ae04c410e80170142188c2b680bd026604e4084822d046e03cc666823119cd08de6918cb3180208ce1dc809e846303cc262819d17f104260b98d3519de2ff40848cd082730034365813904d208d205ec1cd17c601f40c080bc845b2f140798bd28317071c0ab864f038e113422587a08307009c02682a90b7501261148031046606440e181c70b120124553802100c6038406e802101c2038c05081b104e2060c0fc818b02b9060e138802101c2070412c8347030600f4118822d0b49060e1388203025d037655c854b0a0e2c72024c0dd00421b8c0c1804881bb126c0ab80e104b2037454382358ede113c4524233845200c4085822f954e0082085c06301c2042c1be822f002e151c24585ae845f150c73b8572845313442c68000834b055c0d241238246012c68c4225879a0f1c2c6842d0319088e7298c2e81bb012c06e893284430a7c2f6420b8b0a160c6a940938472024a053c1670a46029c5624187830e1a22104c1db0b1a063209ec209000a082a014c13d00522e2c07c8d28843701e45e98d55077215f44964219801a33ea0d4ca7f1c4d031e06381a883e707cc0d4416982d206a20b0c161035102a605481a882fb05f40d44183830606a210bc2510351036606c81a8842b12340d4421185d606a20f7c2250351061e0c381a883d70f740d441e78bf606a20f0ce8f0351076e22881a883af10840d441c988a606a20e3c6190351070e30a81a8836f11540d441a38c2206a20c8c61f0351063623581a882f3119c0d4410b8216005c2d44171835218b4282817c82df176c2fb416d838606442c08d4682c711940d4415b81c6008206bc0d70351055e0b781a8828f218c0a38c02824b12a415f400189fe000427b40d589ca1adc321812a81a31cac12d40238756115c01140c78c3211aa053c0eb00f22d440e88b5c805300a409e4093812e) (q (ReplayFast.packedGroup 6 0x262c00480ff000e008c5c88001003205940108587172e2cd41ec84a907662dbc12384fd039e36f45bc857102ae03940168b59006a087401940358b9e034a016c0430e8d00860118007131600242988023172216440004019800e008c5c880011316002400c816500410066268801902ca014c74140238276000a010c4d118a60eac2c380230875006601485871c7e3a9a008cdc100e1000e63a8019004200b40018c6d1486291426881ab169a03ac63b86650022161c01d4011804213440018c6d005a291452181ab169a03ac63b81650cca00442c84021805a0ed40018c6d1486291463d80cb01922d3463b8e311d5e00840238c811906073c63f8497098e15e406a402d800631b41ca81e0800700d4001802d06ae290c07c8b4d09a201640398000806b00b41cd81e0805b000c01c8035005900e61ab8d9c806b014463d402d800600b401c8c7b0932015c5218a45076a01d434d8d8b022e00d4608804501b100b602b802d18f5000e03c8c650006001c0718bad073e00f463d40798006051a00cc1e1000701ec0018b4d019603e463d8dbd18d9000e03d8063003231b402b807903fe319462b800301c62eb2001c4a70772087c095869b1b1618fc6d2819b0006326c07b81cf1d32304203dc39d072a31b41cd8c7b005a01462c28c64805b12645a6802d18ca07d408c86a10d3e190435d8051024e2f7426083d718fd01e663281c90ae215f463f84cd00020e6c0c6406f9b3a03641bd814d05fd019622687c4809704c43df800705ba1ea404184f5016e0664103404582a6266a013c115041d007e47b84490ef9001600f81cf1cde00840028a8e8043018c75a401f9b3a038c013801f00620082013c1cf18a6007c268858d1b29007e0f08027029e053437985111d4e314c022820d003d009e0f081cf000a0eac01380150096038c058815f00c9012e6ce8395091d009e10680050756072417f8ea71b3a05241ca81ad004e077c0254005839e001473781cf000a314c09286e101b2314c2548d9d0cfa01bc06b82ff07de063a002c1cf000a07b40378eb51b3a00e40d0815a800b0014629865b1b390106076899b1be601046ce407793360362036c425000d01261ca804880d704f401040698c2e070c2b08215137604ba033c41507ed0186191863a809f05ac6c7401b898613946f2801a804f009c008c24f1a1e013c00a801103bd01660318c9501c2079a02bcc7501e631ea02ac1db03ae0632027c3bf154d012e00480da80931014708815505e611f40f3836d002a18d2023c0630a62325201fc03f0092011c09882630062012c5b785831705012e0ab81050062012c2c185688097055c08280310282308a023c131008d0126024815702090126018803f172a05046214047806228942dd403f810604c42dd403d8b0a062201dcc5307560f54013402b87fe0362013cea701b201141b6848108fa11ba00cc03f17bd00363c9875b04be1e8a003c00d000e004e01f805501c6123a006c007001a03940048045189a0db436f81e70902004c06c845b07820482006c0df00d202041eb800d000e07241e8810300323a9c2478015001210f4545809b00d500660038dbd044e2a9c03d86ca801b00345b58b7b01be001c1eb8b890afa006424d8355004d00660068b6b16f60f5c5c4857d01be001c00c802b1d4e001c06f800d16d62dec1eb8b890afa0064015897512e609cc04d8b3f026e2d2a015c97512e624b40de804902c100661eb800d01be001c11381db16d62dec5c4857d12ea25cc00380190b1e029426f802796c217e412280a080330824753400d8382001c00680cb0032009c708866f055d009e06f80690102001c2058027095a0afc06c8dbc804f037c034808115ea09f200cc0df000e040c035400d81be001c081802a800f01f40038021001a006403c80c901c22fea00cc00d0042001c070817a801b008400381b30042001c0708c0101e62fe2003c00d00fa011c03e8019001a00f400380271b3a0124105803a804f038c013403b8cae24b201bc5eb0a89006603e8019001a33bc01381a7017634d40ee80bc805705046174027800e00a4010400d81760034072802700f203ac0158145167500ae729813f168d009e07280271ca600aa013c5c9021a050c612400d804e003401b804b007607fc04a404b828a307a01dc037003200ec0e88027001a051400c8c35099606740718ba48077001c0454037801a009c0a28056801b009c00c803b00fa00340318085039e00dc11f80e9003e021c02580fb013a3512025c03b00c603a400f8087010a073c00c8d1b098a026201bc027009e009c03e80fb023d009e03e8026805313440004027804e00ec06480790096006402c800d00c6090c04281cf0382055c0718bc70112030c6e487c90c9a31ac3368111035d009e00c8079027e05146068c1d01c608fc0ec8ba31856132c0ce4019817600640138029006e01e40ab8061028a3062030c03b1b9204fc62c40378052055c0a28c1b0076372409f8c5a805300a4665810d16bd00a603c80eb16b9009e003802700c20082013c027019201e4003802900c205146144029807600a409f8c6b02ae3722013c027006e055c0a28057027e00ec03380fb1b9231c2033c03b1b92319a02bcc2501f630c201bc00700c1009e07280770055006605d802719a200640728b7b0282) (ReplayFast.packedGroup 5 0x1e543ce802b802203bc3b64029804200b4017800d02ae005c0f5876d005200ac3cd402f8262052a016c371000100ae0c386468053055c3cf80110f2d00862248021026223da011c4491271008616e800118a60084041839700d500862248826803f04c42278902801b314c00080210b1e16540e3803107320dc40e0804b0a9e04c40ab801f001a0b740358830801b055c00080690382044c4b3800d089e254a010c3970001006e2a485e1019e10f2009c41504de07040ab8013184203dc008875a8027004c0ab81c1082a09bc1fc80011ca2380c62f811305ba00bc04187a7089a1d4a009c15704de105454f8aa1002602ac03b826f0026038c1a2401382ae0704137857107f2004c3378dc9068a07041fc866f02ae372420a8a9f1542087400080090106017c0bc81f101e2025c21e824f075a00dc0334013882a09bc62f8013026e3082009c157082a09bc54f8aa100820362008c1130531001e01880028003001c00980070062000400380310022078a00cc01301c9000623b8000802700c40044011800e0124018800080130064003839f0032002469f80110012006469f8157000e01fc6e4819280130064003807f02ae004c6e480e300360e640a280088037308c1cc8c2d187e00f45d44019873a11c400040138002000c1cf839901c604fc0044011827e000a004cd3f1a56355c681803d17ad000600080e10002038c0008063000e00240408157008e01b41ea80110b26164426884a91c5a0ecc0d881fd009a147412c80e7020a013c11a40118002018c0408009000e011c0988eaf005200640fc825901ce0b340088d471a1635942be8012802300040038eaf059a004400d876b110d006e079805b0025006600380290002018c0408009008e04c400880191d3214540df80f300b6084a00cc00700520004036806301020024023813102c6080c26f8e830032120400d81cd004212c420382ef01a100860b680128037000400480630102001c1ea802904060ecc02684df0262055c757801103720474142810705960a9417882b3047a05b4496827506310066000800900c6020400380290406058c0238e8302620044085823902da24b418c8013037209d2009c4e911d500460098001800e0024000801900222e0c4c580f316f2006c0298c4d01c9006e4c5802080231384004810101963484577801b00210086004801b8056109200cc00109c2001c001847d003204040658d210ab601c200cc4e109b6137c26b80091706262c5cb8b65173603cc2bc8b7900322e6424b801b000a36a40ea401988fa121c71185b7084a0d9c6c783bf07a900060118b9109a2001c2128023000e))) (q (q (ReplayFast.packedGroup 4 0x5f40968027000d003e098877c801b055c098877d000700140018537001e0084223800c8007003c001801382ae1e6a007c0030396001429b8022801b055c3d04003800600340ab81cb088e1e82001c001000a14f400182d5001e06dc0f581a302e2075c473400f85aa0b6416e8571001a000c00b815715aa001409881c101520184007834d0d12112418687630eb61e8c3bc81590145003e0e0826f04d21ebc3f0887d1096214424188408007001429e800d002e000c0078011001621f2007c157038211243ad400387f207040db81a302e204b405a8002801b00340d2801703821f24008886c801b0694006801f000a17ac0098179000a17842888025000200a412783eb001d00a62f0802907d601ba014c001001f0ddc007400d803e068c00b800d10d207cc047401f800201544994013805a0812006c1c10f910016000801303ae00ac49981c100561f240068029003e008c008844f005600040098031000a00fc6c7886f045620a2015c4490051007e0098031000200fc6c7801f00530034009815700021e6c018839b02d900860ab878a8027055c0108013005200b43c240298042055c09880130ef600343c481c100561d52009c021001a055c0e08447005a00bc0148759015a1d7400980170ed900a60108447005a00bc00681570052) (ReplayFast.packedGroup 3 0x1a243288b5b000e055c3c940098026001e00380030262055c5584007805a072c0038023000a005c0048011089221b2004c0170262055c0e080a8800f072c0db80030382005c0d181d3000e04b40048d8f0be614140b740098012055c08280d2800f068c00081eb0422005c0db800302ae18b419f80af007e0f5c00c83cf0036007400a80b8800b001400181c100c900160ab81c10eb5000e0018131000a240c227800c800b00041b8800d000604c4002844911e50016001813103821efc0028003026223dc0f580030262001a002c0030262070400288f711fa1efc003c00b1209001601880050a5a14f400181310382)) (q (ReplayFast.packedGroup 1 0x140168792800b002c002400380061124284400782ae0024003800e8013001c001815700ba001c0ab8009000a0034289876d002e1e82006c02d000a) (ReplayFast.packedGroup 0 0x18001000e01a40ab87a30f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24461 : (runProg 6 (evenMask 217) (s24461,get4 s24461 0) p24461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z6188 u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u99 Z2220 99),Z7152,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3244⟩,⟨⟨Z183,Z5522,Z183,Z183⟩,⟨(R u93 Z1286 93),Z6428,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2508 113),(R Z7396 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),(R (R Z5747 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),Z6648,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2680 u124 124),(R Z7670 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4258⟩,⟨⟨Z883,Z6016,Z883,Z883⟩,⟨Z1829,(R Z6860 u104 104),Z1829,Z1829⟩,Z2853,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5397 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z6242,Z1108,Z1108⟩,⟨Z2273,(R Z7231 u88 88),Z2273,Z2273⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z271 u8 8),(R (R Z5578 u60 60) u124 124),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1353,(R Z6468 u88 88),Z1353,Z1353⟩,⟨(R u49 Z2529 49),Z7524,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3696⟩,⟨⟨Z555,Z5802,Z555,Z555⟩,⟨(R u29 Z1555 29),Z6690,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2756,(R (R Z7747 u64 64) u104 104),Z2756,Z2756⟩,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z932,(R Z6056 u88 88),Z932,Z932⟩,⟨Z1858,Z6903,Z1858,Z1858⟩,(R u113 Z2933 113),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5428 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z6288,Z1148,Z1148⟩,⟨(R u46 (R u45 Z2331 45) 46),Z7285,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3359⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5633 u106 106),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1404,Z6546,Z1404,Z1404⟩,⟨(R u49 Z2576 49),(R (R Z7570 u88 88) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3813⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5854 u60 60) u124 124),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1593 93),Z6760,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2780,(R Z7803 u104 104),Z2780,Z2780⟩,Z4546⟩,⟨⟨Z971,(R Z6100 u64 64),Z971,Z971⟩,⟨Z1957,(R (R Z6981 u64 64) u88 88),Z1957,Z1957⟩,Z2999,(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5474 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z6384,Z1203,Z1203⟩,⟨(R u109 Z2424 109),(R Z7337 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5688 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1470 29),(R Z6612 u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2628,Z7625,Z2628,Z2628⟩,Z3868⟩,⟨⟨(R u80 Z757 80),Z5976,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,Z6811,Z1736,Z1736⟩,⟨(R u103 Z2821 103),Z7835,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z5081 u106 106)⟩,⟨⟨(R u28 Z998 28),Z6148,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7083 u88 88),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5324 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5368,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z6204 u104 104),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u99 Z2229 99),(R Z7169 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3260⟩,⟨⟨(R u1 Z195 1),Z5542,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z6436,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2514 113),(R Z7493 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩,⟨⟨(R Z510 u106 106),Z5757,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1505 29),Z6656,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2714 113),(R Z7675 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4277⟩,⟨⟨Z908,Z6024,Z908,Z908⟩,⟨Z1833,Z6865,Z1833,Z1833⟩,Z2868,(R Z5174 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5401 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z6254,Z1119,Z1119⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7251,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u72 Z285 72),(R (R Z5595 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1357 u92 92),(R Z6476 u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2549 113),(R Z7541 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩,⟨⟨(R Z559 u76 76),Z5809,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),(R Z6708 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2763,Z7751,Z2763,Z2763⟩,Z4386⟩,⟨⟨Z941,(R Z6072 u104 104),Z941,Z941⟩,⟨(R Z1870 u104 104),(R Z6916 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2953,(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5439,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z6352,Z1160,Z1160⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7308 u88 88),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3384⟩,⟨⟨(R u72 Z328 72),(R Z5637 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1408 u92 92),Z6554,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2588 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3821⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z6771 u104 104),Z1606,Z1606⟩,⟨Z2784,(R Z7808 u104 104),Z2784,Z2784⟩,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩,⟨⟨Z985,Z6114,Z985,Z985⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7000 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3038,(R (R (R Z5295 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5488 u106 106),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1210,Z6394,Z1210,Z1210⟩,⟨(R u80 Z2480 80),Z7355,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3501⟩,⟨⟨(R u65 Z434 65),(R (R Z5699 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z6620 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2652 u60 60),(R Z7646 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3882⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5984 u88 88),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6821 u88 88) u104 104),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u103 Z2830 103),Z7846,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z5092⟩,⟨⟨Z1002,Z6156,Z1002,Z1002⟩,⟨(R Z2056 u8 8),Z7091,(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3158,Z5331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z6212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2238,(R Z7187 u64 64),Z2238,Z2238⟩,Z3293⟩,⟨⟨(R u65 Z227 65),(R Z5552 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1321 28),Z6444,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7500 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3633⟩,⟨⟨(R u12 Z518 12),(R (R Z5780 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1530 93),Z6668,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2734,(R (R Z7681 u64 64) u88 88),Z2734,Z2734⟩,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z923,Z6034,Z923,Z923⟩,⟨Z1837,(R Z6873 u64 64),Z1837,Z1837⟩,(R (R Z2890 u88 88) u104 104),Z5178⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5405 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,Z6268,Z1139,Z1139⟩,⟨(R u109 Z2321 109),(R Z7266 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨(R u72 Z289 72),(R (R Z5605 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 Z1363 28),(R Z6486 u88 88),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u113 Z2553 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3774⟩,⟨⟨(R Z563 u76 76),(R (R Z5815 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z6724,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2771,(R Z7762 u64 64),Z2771,Z2771⟩,Z4422⟩,⟨⟨Z958,Z6080,Z958,Z958⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6947 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2972 u60 60),(R Z5240 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5451 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z6364,Z1187,Z1187⟩,⟨(R u109 Z2409 109),Z7316,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5647 u60 60) u124 124),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1412,Z6562,Z1412,Z1412⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7605 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3847⟩,⟨⟨Z671,(R (R Z5869 u60 60) u124 124),Z671,Z671⟩,⟨(R u80 Z1648 80),Z6796,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2792,(R (R Z7816 u64 64) u104 104),Z2792,Z2792⟩,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z990,(R Z6124 u88 88),Z990,Z990⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z7013 u104 104),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3044,Z5306⟩⟩,⟨⟨⟨Z141,(R (R Z5496 u60 60) u124 124),Z141,Z141⟩,⟨Z1219,(R Z6404 u88 88),Z1219,Z1219⟩,⟨(R u49 Z2492 49),(R Z7371 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3527⟩,⟨⟨(R u65 Z447 65),(R (R Z5722 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2667,(R (R Z7661 u88 88) u104 104),Z2667,Z2667⟩,Z4130⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z6000 u104 104),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6840 u104 104),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2840,Z5116⟩,⟨⟨(R u28 Z1006 28),(R Z6166 u64 64),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7106 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R Z3205 u110 110),Z5340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5383 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z6224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u12 Z2251 12),Z7217,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3304⟩,⟨⟨Z267,(R (R Z5556 u60 60) u124 124),Z267,Z267⟩,⟨Z1341,(R Z6456 u88 88),Z1341,Z1341⟩,⟨(R u49 Z2525 49),(R Z7506 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3689⟩,⟨⟨Z531,(R (R Z5787 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1534 93),Z6676,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2749,(R Z7741 u104 104),Z2749,Z2749⟩,Z4330⟩,⟨⟨Z927,Z6048,Z927,Z927⟩,⟨(R u99 Z1848 99),(R Z6882 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u49 Z2895 49),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5416 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z6276,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2325 109),Z7274,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨Z298,Z5621,Z298,Z298⟩,⟨Z1380,(R Z6538 u104 104),Z1380,Z1380⟩,⟨(R u113 Z2557 113),Z7552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3797⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1583 93),(R Z6752 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2775,(R Z7799 u104 104),Z2775,Z2775⟩,Z4474⟩,⟨⟨Z967,Z6088,Z967,Z967⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,(R Z2994 u124 124),(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5466 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z6376,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2420 109),Z7322,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩,⟨⟨(R u103 Z342 103),Z5658,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z6604 u104 104),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2614 113),Z7612,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3854⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5958,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1723,(R Z6805 u64 64),Z1723,Z1723⟩,⟨(R Z2811 u39 39),Z7825,(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z5069⟩,⟨⟨(R u28 Z994 28),(R Z6140 u104 104),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7029,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z3048 u124 124),Z5317⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5503 u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1254,(R Z6420 u104 104),Z1254,Z1254⟩,⟨(R u49 Z2503 49),Z7384,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3546⟩,⟨⟨(R u12 Z475 12),(R Z5736 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1494 93),Z6636,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2676 u124 124),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6008,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6847 u64 64),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2846,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z1018,Z6180,Z1018,Z1018⟩,⟨Z2189,Z7130,Z2189,Z2189⟩,Z3211,(R (R Z5349 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5360 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z6194,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u99 Z2223 99),Z7154,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3246⟩,⟨⟨(R u72 Z186 72),Z5523,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1287 93),Z6430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2510 113),(R Z7397 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5750 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1499 93),(R Z6650 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2682 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4262⟩,⟨⟨Z904,Z6018,Z904,Z904⟩,⟨Z1830,(R (R Z6862 u64 64) u104 104),Z1830,Z1830⟩,Z2856,(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5398 u106 106),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1111,Z6244,Z1111,Z1111⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7237 u64 64) u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z273 u8 8),(R (R Z5581 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1354 u92 92),(R Z6470 u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2530 49),Z7525,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩,⟨⟨Z556,(R (R Z5804 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1556 29),Z6692,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2757,Z7748,Z2757,Z2757⟩,Z4374⟩,⟨⟨Z933,Z6062,Z933,Z933⟩,⟨Z1859,Z6907,Z1859,Z1859⟩,(R u113 Z2934 113),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R Z6290 u64 64),Z1154,Z1154⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z7286 u64 64),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3373⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5634 u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1405,Z6548,Z1405,Z1405⟩,⟨(R u49 Z2577 49),(R Z7571 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3816⟩,⟨⟨(R u12 Z580 12),Z5856,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),(R Z6763 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2781,(R Z7804 u104 104),Z2781,Z2781⟩,Z4574⟩,⟨⟨Z972,Z6102,Z972,Z972⟩,⟨Z1969,(R Z6993 u104 104),Z1969,Z1969⟩,Z3018,Z5280⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5476,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1205,Z6386,Z1205,Z1205⟩,⟨Z2435,(R Z7339 u88 88),Z2435,Z2435⟩,Z3496⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6614 u104 104),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2649 u60 60),(R Z7629 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3875⟩,⟨⟨(R u80 Z758 80),Z5978,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1737,Z6812,Z1737,Z1737⟩,⟨(R u103 Z2823 103),(R Z7836 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨Z999,Z6150,Z999,Z999⟩,⟨(R (R Z2053 u8 8) u39 39),Z7085,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u109 (R u93 Z3147 93) 109),Z5327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5369,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z6206,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u99 Z2230 99),(R Z7176 u88 88),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3261⟩,⟨⟨(R u1 Z206 1),(R Z5544 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,Z6438,Z1307,Z1307⟩,⟨(R u113 Z2515 113),Z7494,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5758 u60 60) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1527 93),Z6658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2719 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4278⟩,⟨⟨Z920,(R Z6026 u64 64),Z920,Z920⟩,⟨Z1834,Z6866,Z1834,Z1834⟩,Z2871,(R (R (R Z5175 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5402 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1120,Z6256,Z1120,Z1120⟩,⟨(R u109 Z2318 109),Z7255,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨(R u72 Z286 72),Z5596,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1358,(R Z6478 u88 88),Z1358,Z1358⟩,⟨(R u113 Z2550 113),(R Z7542 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3765⟩,⟨⟨(R Z560 u76 76),Z5810,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),(R Z6712 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2764,(R Z7753 u64 64),Z2764,Z2764⟩,(R Z4394 u106 106)⟩,⟨⟨Z944,Z6074,Z944,Z944⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6918,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2965,Z5212⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5440 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,(R Z6354 u88 88),Z1165,Z1165⟩,⟨(R u46 (R u45 Z2337 45) 46),Z7310,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3385⟩,⟨⟨(R u72 Z329 72),Z5638,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1409 u92 92),Z6556,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2590 49),(R Z7589 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5864,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u28 Z1611 28),Z6772,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2785,(R Z7809 u104 104),Z2785,Z2785⟩,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z986,Z6118,Z986,Z986⟩,⟨(R Z1975 u110 110),(R Z7009 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3041,Z5298⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5490 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1212,(R Z6398 u64 64),Z1212,Z1212⟩,⟨(R (R Z2482 u104 104) u110 110),Z7356,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3503⟩,⟨⟨(R u65 Z440 65),(R (R Z5702 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),(R Z6622 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2653 u60 60),(R Z7648 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3884⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5990,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1761 u97 97),(R Z6822 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u103 Z2832 103),(R Z7848 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z5093⟩,⟨⟨(R u28 Z1003 28),Z6160,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z2121 109),Z7092,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3195,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z6214,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2242,Z7205,Z2242,Z2242⟩,Z3294⟩,⟨⟨(R u65 Z232 65),Z5553,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1322 28),(R Z6446 u64 64),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2522,(R Z7502 u88 88),Z2522,Z2522⟩,Z3635⟩,⟨⟨(R u12 Z519 12),Z5782,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1531 93),(R Z6670 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2742,(R Z7682 u88 88),Z2742,Z2742⟩,Z4314⟩,⟨⟨Z924,Z6036,Z924,Z924⟩,⟨Z1838,Z6876,Z1838,Z1838⟩,(R (R Z2891 u88 88) u104 104),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5409 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z6270,Z1140,Z1140⟩,⟨(R u109 Z2322 109),(R Z7267 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨Z290,(R Z5610 u106 106),Z290,Z290⟩,⟨(R u28 Z1368 28),(R Z6488 u88 88),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u113 Z2554 113),Z7546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩,⟨⟨Z564,(R (R (R Z5840 u60 60) u106 106) u124 124),Z564,Z564⟩,⟨(R u93 Z1580 93),Z6741,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2772,(R Z7767 u64 64),Z2772,Z2772⟩,Z4426⟩,⟨⟨Z959,Z6082,Z959,Z959⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6949,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2979,(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5459,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R Z6370 u104 104),Z1193,Z1193⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7317,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3463⟩,⟨⟨(R u72 Z334 72),Z5648,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6564,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2605 113),(R Z7606 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3848⟩,⟨⟨(R u80 Z708 80),(R (R Z5872 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6798 u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2796,Z7818,Z2796,Z2796⟩,Z5057⟩,⟨⟨(R u28 Z991 28),Z6130,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z7016,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z3045,(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5499,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1224 u8 8),Z6410,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u49 Z2495 49),(R Z7372 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3528⟩,⟨⟨Z455,(R Z5732 u106 106),Z455,Z455⟩,⟨(R u93 Z1491 93),Z6630,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2670,(R (R Z7662 u88 88) u104 104),Z2670,Z2670⟩,Z4134⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6002,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6841,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2841,Z5122⟩,⟨⟨(R u28 Z1007 28),(R Z6168 u64 64),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2150,(R Z7111 u88 88),Z2150,Z2150⟩,(R Z3207 u110 110),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z6232 u64 64),Z1091,Z1091⟩,⟨(R u12 Z2255 12),(R Z7219 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3305⟩,⟨⟨(R Z268 u8 8),(R Z5568 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1342,(R (R Z6462 u88 88) u104 104),Z1342,Z1342⟩,⟨(R u49 Z2526 49),(R Z7508 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3690⟩,⟨⟨Z550,(R Z5798 u106 106),Z550,Z550⟩,⟨(R u93 Z1535 93),Z6680,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2750,(R Z7742 u104 104),Z2750,Z2750⟩,Z4334⟩,⟨⟨Z928,Z6050,Z928,Z928⟩,⟨(R u99 Z1852 99),(R Z6883 u64 64),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 Z2921 113),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z6278,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2326 109),Z7275,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨Z300,(R (R Z5622 u60 60) u124 124),Z300,Z300⟩,⟨Z1400,(R Z6540 u104 104),Z1400,Z1400⟩,⟨(R u113 Z2558 113),Z7553,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1590 93),Z6754,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2776,(R Z7800 u104 104),Z2776,Z2776⟩,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z968,Z6090,Z968,Z968⟩,⟨Z1940,(R Z6958 u64 64),Z1940,Z1940⟩,(R (R Z2995 u106 106) u124 124),(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5469,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1198 u88 88),Z6378,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2421 109),(R Z7324 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩,⟨⟨(R u103 Z346 103),(R (R Z5660 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z6606 u104 104),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7614,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3855⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5962,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1733,(R Z6806 u88 88),Z1733,Z1733⟩,⟨(R Z2812 u39 39),(R Z7826 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z995,Z6142,Z995,Z995⟩,⟨Z2042,Z7054,Z2042,Z2042⟩,(R Z3049 u124 124),Z5318⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5506 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1255 29),Z6422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2505 49),(R Z7387 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3547⟩,⟨⟨Z478,(R Z5737 u106 106),Z478,Z478⟩,⟨(R u93 Z1495 93),Z6638,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2677,(R Z7667 u88 88),Z2677,Z2677⟩,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6010,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6856 u104 104),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2847,(R Z5141 u106 106)⟩,⟨⟨Z1019,Z6182,Z1019,Z1019⟩,⟨Z2199,Z7131,Z2199,Z2199⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5361,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u88 88),Z6196,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z2224 99),(R Z7157 u64 64),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3258⟩,⟨⟨(R Z191 u76 76),Z5526,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),Z6432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2511 113),(R Z7489 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3594⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5751 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),(R Z6652 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2708 113),(R Z7673 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4270⟩,⟨⟨Z906,Z6020,Z906,Z906⟩,⟨Z1831,Z6863,Z1831,Z1831⟩,Z2859,(R Z5172 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5399 u106 106),Z35,Z35⟩,⟨Z1114,(R Z6246 u88 88),Z1114,Z1114⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7249 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3314⟩,⟨⟨(R u72 Z276 72),(R (R Z5584 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1355 u92 92),(R Z6472 u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2531 49),(R Z7539 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3724⟩,⟨⟨Z557,Z5807,Z557,Z557⟩,⟨(R u29 Z1557 29),Z6696,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2760,Z7749,Z2760,Z2760⟩,Z4378⟩,⟨⟨Z934,Z6064,Z934,Z934⟩,⟨Z1860,(R Z6909 u104 104),Z1860,Z1860⟩,Z2942,Z5198⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R Z6292 u64 64),Z1155,Z1155⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z7291 u64 64),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3375⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z5635 u60 60) u106 106) u124 124),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1406,Z6550,Z1406,Z1406⟩,⟨(R u49 Z2579 49),(R Z7572 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3817⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5857 u60 60) u124 124),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1595 93),(R Z6767 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2782,(R Z7806 u104 104),Z2782,Z2782⟩,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z979,Z6106,Z979,Z979⟩,⟨(R (R Z1971 u104 104) u110 110),Z6994,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R Z3023 u60 60),(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5477,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z6388,Z1206,Z1206⟩,⟨(R u80 Z2468 80),(R (R Z7342 u64 64) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3498⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5693,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z6616 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2650 u60 60),(R (R Z7644 u88 88) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3880⟩,⟨⟨Z776,Z5980,Z776,Z776⟩,⟨Z1751,(R Z6817 u64 64),Z1751,Z1751⟩,⟨(R u103 Z2827 103),(R Z7839 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z5088⟩,⟨⟨(R u28 Z1000 28),Z6152,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z7087 u104 104),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u109 (R u93 Z3150 93) 109),Z5328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5370 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1042,Z6208,Z1042,Z1042⟩,⟨(R u99 Z2233 99),Z7178,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3263⟩,⟨⟨(R u65 Z221 65),Z5546,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1309 28),Z6440,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u113 Z2517 113),Z7495,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨Z512,Z5759,Z512,Z512⟩,⟨(R u93 Z1528 93),Z6660,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2720 113),(R Z7678 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4297⟩,⟨⟨Z921,(R Z6028 u64 64),Z921,Z921⟩,⟨Z1835,Z6867,Z1835,Z1835⟩,Z2877,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z6262 u104 104),Z1128,Z1128⟩,⟨(R u109 Z2319 109),(R Z7256 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨(R u72 Z287 72),(R Z5601 u106 106),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1359 u92 92),(R Z6480 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2551 113),(R Z7543 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3767⟩,⟨⟨(R Z561 u76 76),(R (R Z5811 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),Z6714,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2768,(R Z7758 u64 64),Z2768,Z2768⟩,Z4406⟩,⟨⟨Z953,Z6076,Z953,Z953⟩,⟨(R u109 Z1905 109),(R Z6931 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2969 u60 60),Z5213⟩⟩,⟨⟨⟨Z87,Z5441,Z87,Z87⟩,⟨Z1167,(R Z6356 u88 88),Z1167,Z1167⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7312 u104 104),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3386⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5640 u60 60) u124 124),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1410 u92 92),Z6558,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2602 113),Z7590,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3825⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5866 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6778 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2786,(R Z7810 u104 104),Z2786,Z2786⟩,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z988,Z6120,Z988,Z988⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7010 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3042,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1214,(R Z6400 u64 64),Z1214,Z1214⟩,⟨(R u49 Z2490 49),(R Z7361 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩,⟨⟨(R u65 Z441 65),(R (R Z5714 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R Z6624 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2654 u60 60),(R (R Z7651 u64 64) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3885⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5992,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6823 u88 88),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u103 Z2833 103),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u28 Z1004 28),Z6162,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z2122 109),Z7093,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3197,(R (R Z5337 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5379 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z6216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u12 Z2246 12),(R Z7207 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3298⟩,⟨⟨Z244,Z5554,Z244,Z244⟩,⟨(R u28 Z1323 28),(R Z6448 u64 64),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u49 Z2523 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩,⟨⟨(R u12 Z522 12),(R (R Z5783 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1532 93),(R Z6672 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2743,(R (R Z7684 u64 64) u88 88),Z2743,Z2743⟩,Z4319⟩,⟨⟨Z925,Z6038,Z925,Z925⟩,⟨(R u99 Z1846 99),(R Z6877 u64 64),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2892 u88 88) u104 104),Z5181⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5412 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z6272,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2323 109),(R Z7270 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨Z292,(R (R Z5614 u60 60) u124 124),Z292,Z292⟩,⟨(R u28 Z1369 28),(R (R Z6490 u64 64) u88 88),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩,⟨⟨(R u12 Z567 12),(R Z5842 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),(R Z6747 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2773,(R Z7797 u104 104),Z2773,Z2773⟩,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z960,Z6084,Z960,Z960⟩,⟨Z1924,(R Z6951 u104 104),Z1924,Z1924⟩,Z2990,Z5247⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5461 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),(R Z6372 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2411 109),Z7318,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3465⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5650 u60 60) u124 124),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z6566 u64 64),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2612 113),(R Z7607 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3850⟩,⟨⟨(R Z722 u110 110),Z5954,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6799,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2805,Z7819,Z2805,Z2805⟩,(R Z5066 u106 106)⟩,⟨⟨Z992,Z6132,Z992,Z992⟩,⟨(R u103 (R u99 Z2021 99) 103),Z7017,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R Z3046 u124 124),Z5313⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5500 u60 60) u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1226 u8 8),Z6412,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u49 Z2497 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3540⟩,⟨⟨(R u12 Z471 12),(R Z5734 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1492 93),Z6632,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2673,(R (R Z7663 u88 88) u104 104),Z2673,Z2673⟩,Z4146⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6004,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6842,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,Z2843,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z1008,Z6170,Z1008,Z1008⟩,⟨Z2151,(R (R Z7117 u64 64) u88 88),Z2151,Z2151⟩,(R Z3208 u110 110),(R Z5345 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5387 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z6238,Z1095,Z1095⟩,⟨(R u12 Z2257 12),(R Z7228 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3306⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5569 u60 60) u106 106) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1343,(R (R Z6464 u88 88) u104 104),Z1343,Z1343⟩,⟨(R u49 Z2527 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3691⟩,⟨⟨Z551,(R (R (R Z5799 u60 60) u106 106) u124 124),Z551,Z551⟩,⟨(R u93 Z1536 93),Z6682,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2754,(R Z7743 u104 104),Z2754,Z2754⟩,(R Z4342 u106 106)⟩,⟨⟨Z930,Z6052,Z930,Z930⟩,⟨(R u99 Z1853 99),Z6887,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2927 113),Z5188⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5421,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z6280,Z1146,Z1146⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7277 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3353⟩,⟨⟨Z314,Z5623,Z314,Z314⟩,⟨Z1401,Z6542,Z1401,Z1401⟩,⟨Z2574,(R Z7556 u64 64),Z2574,Z2574⟩,Z3800⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1591 93),(R Z6756 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2777,(R Z7801 u104 104),Z2777,Z2777⟩,Z4538⟩,⟨⟨Z969,Z6092,Z969,Z969⟩,⟨Z1943,(R (R Z6974 u88 88) u104 104),Z1943,Z1943⟩,(R (R Z2996 u106 106) u124 124),Z5262⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5470 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z6380,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7335 u88 88) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491⟩,⟨⟨(R u72 Z380 72),(R (R Z5669 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z6608 u104 104),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2616 113),(R Z7617 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3857⟩,⟨⟨(R u80 Z755 80),Z5966,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1734,Z6808,Z1734,Z1734⟩,⟨Z2815,(R Z7832 u64 64),Z2815,Z2815⟩,Z5071⟩,⟨⟨Z996,Z6144,Z996,Z996⟩,⟨Z2047,(R Z7067 u64 64),Z2047,Z2047⟩,(R Z3050 u124 124),(R Z5320 u106 106)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5507 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1278,Z6424,Z1278,Z1278⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3555⟩,⟨⟨Z491,(R (R Z5740 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1496 93),Z6640,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2678 u124 124),(R Z7668 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4253⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6012,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6857 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2850,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨Z1025,Z6184,Z1025,Z1025⟩,⟨(R (R (R Z2211 u35 35) u41 41) u47 47),(R Z7145 u104 104),(R (R (R Z2211 u35 35) u41 41) u47 47),(R (R (R Z2211 u35 35) u41 41) u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5356 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5363,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),(R Z6202 u104 104),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2225,Z7165,Z2225,Z2225⟩,Z3259⟩,⟨⟨Z194,(R (R Z5529 u60 60) u124 124),Z194,Z194⟩,⟨(R u93 Z1293 93),Z6434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2512 113),Z7491,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5754 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1503 29),Z6654,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2713 113),(R Z7674 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4274⟩,⟨⟨Z907,Z6022,Z907,Z907⟩,⟨Z1832,Z6864,Z1832,Z1832⟩,Z2867,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,(R Z6248 u88 88),Z1117,Z1117⟩,⟨(R (R Z2293 u76 76) u124 124),Z7250,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u72 Z277 72),Z5593,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1356 u92 92),(R Z6474 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2532 49),(R Z7540 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩,⟨⟨Z558,(R (R Z5808 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1564 29),(R Z6700 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2762,Z7750,Z2762,Z2762⟩,Z4382⟩,⟨⟨Z936,(R Z6070 u104 104),Z936,Z936⟩,⟨Z1864,Z6910,Z1864,Z1864⟩,Z2946,Z5199⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5436 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z6350,Z1158,Z1158⟩,⟨(R u46 (R u45 Z2335 45) 46),Z7307,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3382⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z5636 u106 106),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1407 u92 92),Z6552,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2586 49),(R Z7574 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3818⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5861 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1604,Z6769,Z1604,Z1604⟩,⟨Z2783,(R (R Z7807 u64 64) u104 104),Z2783,Z2783⟩,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z980,Z6108,Z980,Z980⟩,⟨(R (R Z1972 u104 104) u110 110),Z6995,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3037,Z5284⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5478 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1208,Z6392,Z1208,Z1208⟩,⟨(R u80 Z2471 80),(R Z7354 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3500⟩,⟨⟨Z406,(R (R Z5695 u60 60) u124 124),Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z6618 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2651,(R Z7645 u88 88),Z2651,Z2651⟩,Z3881⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5982 u88 88),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6819 u88 88),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u103 Z2829 103),Z7844,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z5089⟩,⟨⟨Z1001,Z6154,Z1001,Z1001⟩,⟨(R (R Z2055 u8 8) u39 39),Z7089,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u109 (R u93 Z3151 93) 109),Z5330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5373,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z6210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z2235 99),Z7181,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3292⟩,⟨⟨(R u65 Z226 65),(R (R Z5548 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1318 28),Z6442,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u113 Z2519 113),Z7497,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩,⟨⟨(R u12 Z513 12),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1529 93),Z6664,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2731,(R Z7680 u88 88),Z2731,Z2731⟩,Z4298⟩,⟨⟨Z922,Z6030,Z922,Z922⟩,⟨Z1836,(R Z6868 u64 64),Z1836,Z1836⟩,(R (R Z2889 u88 88) u104 104),(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5404,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R Z6264 u104 104),Z1131,Z1131⟩,⟨(R u109 Z2320 109),(R Z7265 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩,⟨⟨(R u72 Z288 72),Z5603,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1360,(R Z6484 u88 88),Z1360,Z1360⟩,⟨(R u113 Z2552 113),(R Z7544 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3769⟩,⟨⟨(R Z562 u76 76),(R (R Z5814 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),Z6715,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2769,Z7761,Z2769,Z2769⟩,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z957,Z6078,Z957,Z957⟩,⟨(R u109 Z1906 109),Z6946,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2970 u60 60),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z5442,Z88,Z88⟩,⟨Z1172,Z6362,Z1172,Z1172⟩,⟨(R u46 (R u45 Z2339 45) 46),Z7314,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3388⟩,⟨⟨(R u72 Z332 72),(R (R Z5644 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1411 u92 92),Z6560,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2603 113),Z7591,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5867 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),(R Z6794 u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2787,(R (R Z7811 u64 64) u104 104),Z2787,Z2787⟩,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z989,(R Z6122 u88 88),Z989,Z989⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z7011 u104 104),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z3043,(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5492 u106 106),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1216,(R Z6402 u88 88),Z1216,Z1216⟩,⟨(R u49 Z2491 49),(R Z7370 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3506⟩,⟨⟨(R u65 Z446 65),(R Z5718 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2661,(R (R Z7660 u88 88) u104 104),Z2661,Z2661⟩,Z4126⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5998 u104 104),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6828 u64 64) u88 88),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2835,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z1005,Z6164,Z1005,Z1005⟩,⟨(R u109 Z2128 109),Z7100,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3199,Z5339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5381,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z6218,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u12 Z2249 12),Z7208,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3299⟩,⟨⟨Z247,Z5555,Z247,Z247⟩,⟨Z1327,(R Z6454 u88 88),Z1327,Z1327⟩,⟨(R u49 Z2524 49),(R Z7505 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩,⟨⟨Z524,(R (R Z5786 u60 60) u124 124),Z524,Z524⟩,⟨(R u93 Z1533 93),Z6674,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2748,(R (R Z7687 u64 64) u88 88),Z2748,Z2748⟩,Z4326⟩,⟨⟨Z926,Z6046,Z926,Z926⟩,⟨(R u99 Z1847 99),(R Z6880 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2893,Z5182⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5415 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z6274,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2324 109),(R (R Z7271 u64 64) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3333⟩,⟨⟨Z293,Z5620,Z293,Z293⟩,⟨(R u28 Z1370 28),(R (R Z6492 u64 64) u88 88),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u113 Z2556 113),(R Z7551 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3795⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1582 93),Z6748,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2774,(R Z7798 u104 104),Z2774,Z2774⟩,Z4470⟩,⟨⟨Z962,Z6086,Z962,Z962⟩,⟨Z1936,Z6952,Z1936,Z1936⟩,(R (R Z2993 u106 106) u124 124),Z5253⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5464,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z6374,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7319 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3467⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5657,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z6602 u104 104),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7611 u64 64) u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3852⟩,⟨⟨Z724,Z5956,Z724,Z724⟩,⟨Z1712,Z6800,Z1712,Z1712⟩,⟨(R Z2810 u39 39),(R Z7822 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z5067⟩,⟨⟨Z993,(R Z6138 u104 104),Z993,Z993⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z7021 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R Z3047 u124 124),Z5314⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5501,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1227 u8 8),(R Z6418 u104 104),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u49 Z2499 49),(R Z7382 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3545⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1493 93),Z6634,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2675 u124 124),(R (R Z7664 u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6006,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u99 Z1799 99),Z6845,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2844,Z5133⟩,⟨⟨(R u28 Z1009 28),Z6178,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2156,(R Z7129 u104 104),Z2156,Z2156⟩,(R Z3209 u110 110),Z5348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5388,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z6240,Z1107,Z1107⟩,⟨(R u12 Z2260 12),(R (R Z7230 u88 88) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3310⟩,⟨⟨(R Z270 u8 8),Z5572,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1352,(R Z6466 u88 88),Z1352,Z1352⟩,⟨(R u49 Z2528 49),(R Z7523 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3694⟩,⟨⟨Z554,(R Z5800 u106 106),Z554,Z554⟩,⟨Z1553,Z6684,Z1553,Z1553⟩,⟨Z2755,(R Z7745 u104 104),Z2755,Z2755⟩,Z4354⟩,⟨⟨Z931,(R Z6054 u88 88),Z931,Z931⟩,⟨(R u99 Z1854 99),Z6901,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2928 113),Z5189⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),Z6284,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z7282 u64 64),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3357⟩,⟨⟨(R Z321 u8 8),(R Z5632 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1403,Z6544,Z1403,Z1403⟩,⟨Z2575,Z7559,Z2575,Z2575⟩,Z3811⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5853,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1592 93),Z6757,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2778,(R (R Z7802 u64 64) u104 104),Z2778,Z2778⟩,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z970,Z6094,Z970,Z970⟩,⟨Z1956,(R Z6975 u88 88),Z1956,Z1956⟩,(R (R Z2998 u106 106) u124 124),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z6382,Z1200,Z1200⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7336 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3493⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5675,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z6610 u104 104),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7622 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3866⟩,⟨⟨(R u80 Z756 80),Z5974,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1735,(R Z6810 u104 104),Z1735,Z1735⟩,⟨Z2818,Z7833,Z2818,Z2818⟩,Z5079⟩,⟨⟨(R u28 Z997 28),Z6146,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z2051 u39 39),Z7082,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3051,Z5323⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5518 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),Z6426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2507 113),(R Z7394 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩,⟨⟨Z502,(R (R Z5744 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1497 93),Z6644,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2679 u124 124),(R Z7669 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4254⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6014,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z6858 u104 104),Z1818,Z1818⟩,Z2852,Z5148⟩,⟨⟨Z1031,(R Z6186 u88 88),Z1031,Z1031⟩,⟨(R u99 Z2217 99),(R Z7146 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3242,Z5357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24461 ok24461)
