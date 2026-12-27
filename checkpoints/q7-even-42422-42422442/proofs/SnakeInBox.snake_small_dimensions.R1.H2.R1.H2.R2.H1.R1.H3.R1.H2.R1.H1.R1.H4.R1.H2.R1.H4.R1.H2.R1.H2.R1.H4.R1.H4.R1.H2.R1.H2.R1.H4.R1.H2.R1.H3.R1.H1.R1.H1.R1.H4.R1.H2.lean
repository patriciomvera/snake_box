import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 15033720928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 9371900848231422787630) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 107762541953080) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 878297594512916496) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 9298059812248247402512) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206733) (lf 9150593972437638709312) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028053) (lf 1071986464089030764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938927759) (lf 112161461657676) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418983) (lf 9372062969021915398174) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 1062934733338279944) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 140746884169740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671546503) (lf 918834390481076278) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 7822230229749414133804) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130533258775068692) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8560226089090658467876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1144050657881211000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 7527172400960118521908) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 107762541969476) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490004101) (lf 1008913528579162128) (lf 13490004101) (lf 13490004101)) (node (lf 167130062766124) (lf 9372080975723843518480) (lf 167130062766124) (lf 167130062766124)) (node (lf 7852433477) (lf 9372062992111659581512) (lf 7852433477) (lf 7852433477)) (node (lf 8523817079) (lf 140754334695542) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957263) (lf 918828887084392492) (lf 5435957263) (lf 5435957263)) (node (lf 499763) (lf 11678318638) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 1130493675819008012) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 140747018387470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156136825651220) (lf 918839882200670272) (lf 156136825651220) (lf 156136825651220)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 1153055656166457382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1116985076229275664) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 138002668585030) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 95668115193886) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 9298276022413756923988) (lf 974931) (lf 974931)) (node (lf 9372063017957968363702) (lf 936823494653034504) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675923) (lf 810743594935025710) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 954868685393788992) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 698139315632504846) (lf 15101321425) (lf 15101321425)) (node (lf 141303956119745) (lf 6125057705276382412822) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15101075615) (lf 13423108168) (lf 15101075615) (lf 15101075615)) (node (lf 125907840344261) (lf 9298113870836938735660) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 936838892849070116) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 9076734940747651481668) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 9371756716550672252944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681615) (lf 9298276005921082507318) (lf 16040681615) (lf 16040681615)) (node (lf 68727329415221) (lf 1062963871671484496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 774698310208405636) (lf 10603749406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098977826827436180) (lf 9371810767442782191646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 698140414741495816) (lf 761931) (lf 761931)) (node (lf 141303956300009) (lf 7674521151578461880332) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10182981059645083369476) (lf 1144009973803499566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980123837) (lf 15033761888) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 140747891392526) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 747687702794911780) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 1117004870861127756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 9150404811357684154414) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 882796796832153638) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 9076861048134287851600) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 1135030262339436640) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035209) (lf 9371954891426951331886) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 138002668585016) (lf 1941613) (lf 1941613))) (node (node (lf 1188989884648439812) (lf 864780748316999696) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 116557896908816) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 138551351017536) (lf 15101206673) (lf 15101206673)) (node (lf 136905641074869) (lf 1108015261108060268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745222795) (lf 136350717468792) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 819749701456150572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389402717) (lf 1098963530357309448) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 9076861010750892507148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615985488007) (lf 1008913531129298998) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9076734923155465437220) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 7379409277394614468624) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921869) (lf 9371846808334429126708) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 1044942876092203076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110512261177481) (lf 13087408144) (lf 110512261177481) (lf 110512261177481)) (node (lf 3691405331) (lf 1008898686111711262) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319301) (lf 9150593979034708475980) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260727) (lf 1153002877594271752) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5435957257) (lf 1008900885470511148) (lf 5435957257) (lf 5435957257)) (node (lf 1548467) (lf 1008905283852566580) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1130511268005314572) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 1153052356020912142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081172555022350) (lf 1008913531800387648) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1614019) (lf 7822320301741961707564) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130537656955863062) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1098992666072973368) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 7379472327789397770256) (lf 3020251173) (lf 3020251173)) (node (lf 121510062301325) (lf 9150485880549023481910) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983726) (lf 138004547862598) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3020038157) (lf 864780749256523806) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 98966650126366) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 139653010145376) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 9002947931467330224136) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 918844286421270600) (lf 4362575925) (lf 4362575925)) (node (lf 17248821457) (lf 85221681070094) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124213952) (lf 8560027923010472411158) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 123158188507280) (lf 1135017070347386952) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1153051260133146692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 9150404794865009737744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855844003982) (lf 9298059838636526469184) (lf 130855844003982) (lf 130855844003982)) (node (lf 68727329300533) (lf 1098992668690514000) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 918828891447050372) (lf 1134993975838007326) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 9150503881753393463326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 7674584201973245181964) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12147925125) (lf 918833285130903604) (lf 12147925125) (lf 12147925125)) (node (lf 1135012671898681516) (lf 16644374648) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 936838887815708708) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 8265006131814288850990) (lf 7047028807) (lf 7047028807)) (node (lf 128108474212521) (lf 936839992360697894) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 16643981379) (lf 127005875314855) (lf 127005875314855)) (node (lf 127556839309448) (lf 9372080992216517935150) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792429613) (lf 130852286480440) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 92918464454791) (lf 900827137522073616) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 123154966773776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9372081002112122585152) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 140754334613612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745353871) (lf 878297596391964716) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220062870) (lf 954857690277511212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761941) (lf 140747891343368) (lf 761941) (lf 761941)) (node (lf 9445872513900345000124) (lf 6051207674188580175886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237129) (lf 13087719478) (lf 1237129) (lf 1237129)) (node (lf 17114325167) (lf 7822239236948668891180) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 140748628885542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 9297870661063897497616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1071964473856475204) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1134986279256612880) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 1144006674933071902) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 139651667968076) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672243) (lf 1153012773199069192) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9731956873) (lf 13087637548) (lf 9731956873) (lf 9731956873)) (node (lf 1564851) (lf 900819992307105846) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1044920335097200652) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 7674584206371291693076) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10671546511) (lf 13087801408) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 140753326932024) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 9150359758868735950864) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 116560447045686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 138005084799046) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 918821190502998046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 991317) (lf 138555109113976) (lf 991317) (lf 991317)) (node (lf 66528440295481) (lf 1153051256106614792) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 1008901980485435427) (lf 14161436819) (lf 14161436819)) (node (lf 4094074925) (lf 1135017068535447624) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 137998239318030) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1153029266813255702) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 954875276826345539) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 9298276000423524368428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1098968479434702884) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 1062963868517138502) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 3154468879) (lf 9150449830861283524624) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 9150503900445091135552) (lf 1712209) (lf 1712209)) (node (lf 112434676557187076642734132) (lf 1130533264412213352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 17043571204103) (lf 94569275613228) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424767508519) (lf 123155906297886) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 7674593209172499939340) (lf 1040507) (lf 1040507))) (node (node (lf 954862087049461892) (lf 12080021539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 1144050656069271672) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 137998641856532) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 14228676692) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 7822320302841473335342) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 1062940781927301158) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260741) (lf 1153055660864077932) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 7379562419573154644020) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639725) (lf 135250333057080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731907717) (lf 954852740864573456) (lf 9731907717) (lf 9731907717)) (node (lf 3154485265) (lf 138548129792016) (lf 3154485265) (lf 3154485265)) (node (lf 16309182611) (lf 136352864600136) (lf 16309182611) (lf 16309182611)) (node (lf 9150688575524852891828) (lf 140753461534830) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1140973581) (lf 864785697394393132) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023605) (lf 1144008874627416108) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305045) (lf 698139315498287116) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 7674584203072756809742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 1135014320695902262) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 85222218055702) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 9076861025044543668262) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 900812294115098640) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 138550545711156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538450182190) (lf 1130538759554515012) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9597722763) (lf 1144021517400522768) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 123159530176596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775440055) (lf 882780298453483528) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 114908697043081) (lf 1135014320024813612) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466539) (lf 1116992774421282870) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1071941932861472780) (lf 1826975) (lf 1826975)) (node (lf 141304358772929) (lf 140747421040660) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140077751713934) (lf 918844280247222307) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 1044942872669372484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 9150368766067990708240) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9371954895824997842998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 17180876870) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743109) (lf 1008895937332641822) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256201) (lf 698134917183275016) (lf 6510256201) (lf 6510256201)) (node (lf 8121131065) (lf 666609714423037964) (lf 8121131065) (lf 8121131065))) (node (node (lf 5704425491) (lf 11677491246) (lf 5704425491) (lf 5704425491)) (node (lf 8389107757) (lf 13691584588) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1062934733740933134) (lf 843843) (lf 843843)) (node (lf 3260675) (lf 9076861016248450646038) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 13690830883) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1130538757407031332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 140753326932038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 107213659176976) (lf 10134610055) (lf 10134610055)) (node (lf 7449600047) (lf 7822320286348798918672) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 9150539929242110165056) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96216999387275) (lf 100066833752118) (lf 96216999387275) (lf 96216999387275)) (node (lf 93694038668630720082395158) (lf 136350046027806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 936833943771676680) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 1062926485121597452) (lf 2056427) (lf 2056427))) (node (node (lf 2080563207) (lf 1144013272338382900) (lf 2080563207) (lf 2080563207)) (node (lf 8523341879) (lf 95669054717996) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 137998641971220) (lf 1990891) (lf 1990891)) (node (lf 3424531) (lf 1062939679261245476) (lf 3424531) (lf 3424531))) (node (node (lf 8412490009117514285188) (lf 1144030864524427348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 9150503890549486485550) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1107976778201088038) (lf 1925227) (lf 1925227)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 15033172035) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035269) (lf 123156980039726) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 138001863180344) (lf 15906726091) (lf 15906726091))) (node (node (lf 1188959098322862084) (lf 810737552788455440) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 34637770711055) (lf 9371846788543219826704) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 9298167925027583557696) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1130534364192292972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745239183) (lf 116559507521571) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 9372080983420424912926) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 1130533257969762312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 8707800028486463782924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282224791) (lf 918834384642531382) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1071941933398343700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 8707800041680603316260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 1144052854756982908) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 8265042163909842763828) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 138001863196740) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110512261111941) (lf 9663963152) (lf 110512261111941) (lf 110512261111941)) (node (lf 167128854790160) (lf 819747501761806366) (lf 167128854790160) (lf 167128854790160)) (node (lf 5704818709) (lf 8265096220299510841420) (lf 5704818709) (lf 5704818709)) (node (lf 69827109511223) (lf 7674476113383164837896) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1140957193) (lf 918841537910636588) (lf 1140957193) (lf 1140957193)) (node (lf 1007677) (lf 864790095776448564) (lf 1007677) (lf 1007677)) (node (lf 16980353229) (lf 747682759690207244) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 9076861011850404134926) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 156136825651212) (lf 954868685058244672) (lf 156136825651212) (lf 156136825651212)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130533258909286422) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 936856480001851448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 1144006673993547792) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 105565330604086) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 127553751547974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957195) (lf 810737553727979550) (lf 1140957195) (lf 1140957195)) (node (lf 64324987412501) (lf 9297942726354516951070) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 9372062998708729348180) (lf 679959) (lf 679959)) (node (lf 1144050661371822262) (lf 1044909887320539144) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 3422724115) (lf 3422724115)) (node (lf 2056347) (lf 1008911880922333248) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 698140415144149006) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124410592) (lf 7231862349700968775702) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1581201) (lf 13422362691) (lf 1581201) (lf 1581201)) (node (lf 112713432342661) (lf 9371900847131911159852) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1130517866685792292) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 1153035866970128452) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 7084369458605781860368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 7822320312737077985344) (lf 16040845455) (lf 16040845455)) (node (lf 68727597867093) (lf 1130533262801600592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918813498284261508) (lf 13087522846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 738675560167014408) (lf 778315) (lf 778315)) (node (lf 141303956283625) (lf 8707538819708075819020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925139) (lf 819754099167117364) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 1117015864165466208) (lf 12685058221) (lf 12685058221)) (node (lf 548899) (lf 698140415546802196) (lf 548899) (lf 548899)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927598900822020) (lf 1135019264605519939) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436416071) (lf 9297978763947629002798) (lf 5436416071) (lf 5436416071)) (node (lf 128108608430249) (lf 1130511269750145062) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 1153051260938453072) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 96218610196615) (lf 1135030264486920288) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557309112516) (lf 136351119769646) (lf 127557309112516) (lf 127557309112516)) (node (lf 68726792478797) (lf 138004279394360) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1188989885118226438) (lf 900799095143424016) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 855780147877691534) (lf 9150539902853831098384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085556937) (lf 139650862661696) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461525) (lf 1108015258960576620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96217938911367) (lf 138549740724348) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974220161190) (lf 864785697729937452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794717) (lf 1130537656016338952) (lf 794717) (lf 794717)) (node (lf 139104664527069) (lf 1153051256375050252) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 819742003734659206) (lf 12214255651) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 9371756731943835041836) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 140747891441684) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1153035864822644772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 92919873962120) (lf 7822131135164449013776) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551710789) (lf 112162266251316) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 1130531062973005892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490266249) (lf 1116982327450206224) (lf 13490266249) (lf 13490266249)) (node (lf 92487031301390908245950482) (lf 11275583518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 9298167931624653324364) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 1153003977105915912) (lf 8523800679) (lf 8523800679))) (node (node (lf 79724190736521) (lf 1008900880973979692) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 12080971828) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 85221546967052) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 1153056754067488782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288081174635470870) (lf 12885426211) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1663171) (lf 109962706092076) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1107970730551590934) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1107999865461932088) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3178869) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 7527046280379342618640) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323533) (lf 9371846809433940754486) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 130852286480454) (lf 1990771) (lf 1990771))) (node (node (lf 5167521805) (lf 900809546275553310) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986536471) (lf 9298276029010826690656) (lf 7986536471) (lf 7986536471)) (node (lf 2039929) (lf 1153035862943596552) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 918829986596020270) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 954873083440300104) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 137998239203342) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564758855778496) (lf 9076536757075279380502) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 303139) (lf 1144024264971190339) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527)) (node (lf 3178809) (lf 1153055658179723332) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 9297978747454954586128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065159822) (lf 9371846814931498893376) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329169461) (lf 1107999867945271376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891648401540) (lf 1135014319085289502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772796951) (lf 116558836432926) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 85221278416904) (lf 1810635) (lf 1810635)) (node (lf 140754200477928) (lf 8707601870102859120652) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295408773) (lf 1008905279020367907) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 16912810108) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 1107975676205924388) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063557) (lf 14227767331) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528713) (lf 105564793733166) (lf 4899528713) (lf 4899528713)) (node (lf 136904835670185) (lf 1130517866820010022) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 16644595832) (lf 127004935774343) (lf 127004935774343)) (node (lf 127557309112456) (lf 7379517383576880857140) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792233005) (lf 138004682096696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110510650499207) (lf 918823943845543952) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 9150593946049359642640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696403) (lf 7822338331533634011208) (lf 696403) (lf 696403)) (node (lf 9298276040563618513108) (lf 1099009161364930670) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6420178585566483398790) (lf 810742501865848876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953558581) (lf 11544100908) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 140746616168456) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 1153003977508569102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220745) (lf 1116999922186387510) (lf 1220745) (lf 1220745)) (node (lf 17114325151) (lf 8264961094718503436332) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1130494776001740822) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1153029267886997542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 774711504548495376) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551661581) (lf 9150593965840568942644) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 1098986071620747332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2885787659) (lf 1135014318145765392) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 6420241643651337650206) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 9298276018015710412876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 936823494652919816) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114908697059465) (lf 1116987273641295907) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564843) (lf 954863187835650102) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (node (lf 141304359002305) (lf 882786895388934164) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14966579351) (lf 1135012667535679552) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181701) (lf 8265060173910305767468) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986815079) (lf 1130494776941264932) (lf 7986815079) (lf 7986815079)) (node (lf 3178801) (lf 140753461166136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 7315234853) (lf 9297933711458680799248) (lf 7315234853) (lf 7315234853)) (node (lf 8117504253868195217548) (lf 123157516910646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 135250333057094) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 918841536971112478) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 794697) (lf 139654620758136) (lf 794697) (lf 794697)) (node (lf 8121147449) (lf 1153055654153191432) (lf 8121147449) (lf 8121147449))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499765) (lf 1144024267790205000) (lf 499765) (lf 499765)) (node (lf 827459) (lf 936833944174329870) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 140747555258390) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 7084360467899201519662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 1098968477287219236) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 140751447654470) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 734173610343907344) (lf 9597689991) (lf 9597689991)) (node (lf 7449468971) (lf 9298023783451228373008) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 25840603766799) (lf 107213927809068) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 9150593953745941037086) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 1130511267736879112) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 8707610877302113878028) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 1144052855092527228) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1153029267752779812) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 1117009263874179139) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 109962840309806) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 1130533259983028262) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293509) (lf 1153056760375722092) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 17046986878) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679563) (lf 8265006135112823734324) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 138005219033144) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92918464454789) (lf 954842291477438480) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461201) (lf 139647641436176) (lf 4362461201) (lf 4362461201)) (node (lf 1089987672217763986) (lf 138551887888456) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 9298262528114529304756) (lf 1108019659154571380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898509) (lf 900814494413422636) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405189058262908980) (lf 819750800967778350) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101305037) (lf 666609718919331852) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 1153011674090078222) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 7379562415175108132908) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 137998776188950) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 1153051258119880742) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 918826692624613392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 139650057355316) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 140750642962500) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624254603) (lf 92369916772382) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9150359766565317345310) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 136353669906516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 7674728314962298044424) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026940557) (lf 1144008874291871788) (lf 14026940557) (lf 14026940557)) (node (lf 1466523) (lf 1135007172930797622) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1098963530625744908) (lf 17114587295) (lf 17114587295)) (node (lf 141304224751841) (lf 9002947938064399990804) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1302673) (lf 918844288233209928) (lf 1302673) (lf 1302673)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1130511269615927332) (lf 7449927751) (lf 7449927751)) (node (lf 3277107) (lf 140750642266180) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 9297942718657935556624) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 136351656640566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 17181925446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 1008913529518686238) (lf 112709673787525) (lf 112709673787525)) (node (lf 846776247694688404) (lf 7527136360068471586846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967253) (lf 1130480481410842632) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 7674512144379207122956) (lf 8121032761) (lf 8121032761))) (node (node (lf 3556941829) (lf 13087653934) (lf 3556941829) (lf 3556941829)) (node (lf 1024061) (lf 1135019267558703180) (lf 1024061) (lf 1024061)) (node (lf 843811) (lf 1071941932995690510) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 1153051257046138902) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 7084369475098456277038) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 140748495478820) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3522875) (lf 140753461166150) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 774708755769425936) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 8265042144118633463824) (lf 7449468943) (lf 7449468943)) (node (lf 1513254010118275088) (lf 9298113881832055013440) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 105564391891008) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 138549069316126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130517864806744072) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 140746884055052) (lf 2072701) (lf 2072701))) (node (node (lf 3691241495) (lf 1144021519816441908) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 9297942734051098345516) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 1098968476817080356) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 1144030862041055299) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 9298077843139431333934) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1130538757541249062) (lf 7449976939) (lf 7449976939)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 9150593962542034059310) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 10402447416) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205138888510980100) (lf 810727102260609040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 112159850332176) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 9371954901322555981888) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 1099008061853302892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 96217938911371) (lf 1376419) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 783720904437121068) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 1071941932593037320) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 9002947933666353479692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159239) (lf 954863187500105782) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 98967589650476) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1098963531162615828) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8781587017975575740452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 1144052856904466556) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 109963242962996) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 936856485035114564) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11342585993) (lf 10939924496) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 900812295054622750) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 116561923440716) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 1152998479547695112) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 954857689941966892) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751533025017898) (lf 900818892795478068) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 85221546852364) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1153051256509267982) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072875734794252) (lf 954868679756505152) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1071941933532561430) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 140750642249784) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 6420241635954756255760) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 9150449851752004452406) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 138004279394374) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020005387) (lf 810734798842003486) (lf 3020005387) (lf 3020005387)) (node (lf 31339638464533) (lf 9371729702649489375262) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 136354475212896) (lf 974919) (lf 974919)) (node (lf 1117028513516142774) (lf 140746615734280) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10109185075051545919507) (lf 864786796906020910) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9224227824150015983770) (lf 12886278208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305041) (lf 738675560569667598) (lf 15101305041) (lf 15101305041)) (node (lf 1157564759124410560) (lf 738672806958759958) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1843345) (lf 13423370312) (lf 1843345) (lf 1843345)) (node (lf 117111478853765) (lf 123156845821996) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1153049061109858372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 7379517363785671557136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783577290) (lf 109964048269376) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727597867061) (lf 1071971070926241872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7527046280383705464964) (lf 1116979577060089886) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319459988) (lf 8265060166213724373022) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12765696389844770111562) (lf 1130493675550572552) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1153058410315284712) (lf 1153003977374351372) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408787) (lf 900818892459933748) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 1135030262674980960) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1153012775078117412) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1135019269370642508) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9371765740242601426990) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 91269867552806) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 1153055658985029712) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 1144037461594194016) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362699776136) (lf 138550143057966) (lf 114362699776136) (lf 114362699776136)) (node (lf 68726792478765) (lf 129752774836280) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1188989885118226436) (lf 900809545336029200) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1071961176664260774) (lf 9298113855443775946768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724066449) (lf 9298276011418640646208) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461493) (lf 1130538762238869612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480967) (lf 139649252352126) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220161174) (lf 900814494748966956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 1107970729612066824) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 1153052355886694412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237141) (lf 12215148598) (lf 1237141) (lf 1237141)) (node (lf 17114325175) (lf 7379517379178834346028) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9076861023945032040484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 86871082516496) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 8265096207105371308084) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1062957274601717828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454313395251101828) (lf 1116971880478695440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282405043) (lf 1116985077168799774) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 136353133035596) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162423) (lf 7674584199774221926408) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9731956877) (lf 1008913530458210348) (lf 9731956877) (lf 9731956877)) (node (lf 1548443) (lf 1135006073419169844) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 137998105100300) (lf 1040479) (lf 1040479)) (node (lf 9408965512754617893054) (lf 6051207677487115059220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081174635470862) (lf 12886237248) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1728707) (lf 9150485875051465343020) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1130538756467507222) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 140751447654456) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 7822194185559232315408) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 138004682096710) (lf 7986913395) (lf 7986913395))) (node (node (lf 5167489029) (lf 900806791725080606) (lf 5167489029) (lf 5167489029)) (node (lf 93091568025198314593337380) (lf 7084369466302363254814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794709) (lf 9372063005305799114848) (lf 794709) (lf 794709)) (node (lf 8121147509) (lf 1153049057083326472) (lf 8121147509) (lf 8121147509))) (node (node (lf 12013723795) (lf 918841538044854318) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 13423149128) (lf 532541) (lf 532541)) (node (lf 843877) (lf 882790748645785614) (lf 843877) (lf 843877)) (node (lf 1157563659344150720) (lf 1153011674626949142) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 138550008840236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 1153056757691367492) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 130856783577230) (lf 8265060184905422045248) (lf 130856783577230) (lf 130856783577230)) (node (lf 112434676557187077582258228) (lf 1130538760359821392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9150539910550412492830) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056413) (lf 74775045537800) (lf 2056413) (lf 2056413)) (node (lf 140754200461544) (lf 9076536751577721241612) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14295670933) (lf 1008905283517022260) (lf 14295670933) (lf 14295670933)) (node (lf 4362592311) (lf 17047027838) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 140748494667812) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 14228414548) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 9298023799943902789678) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1044926383417786406) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 1153052362329145452) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 8264961099116549947444) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429720636300764741676) (lf 134150821412920) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11342520455) (lf 918813493921603600) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 9298167898639304491024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 112163608428616) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 1108016360619688046) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 810742495423397932) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 1116987276863143980) (lf 66524279136309) (lf 66524279136309)) (node (lf 761933) (lf 140754333794312) (lf 761933) (lf 761933)) (node (lf 9335178535360133824700) (lf 6125057700878335901710) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10067542152) (lf 1135007172595253302) (lf 10067542152) (lf 10067542152)) (node (lf 1581121) (lf 100067101294636) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 137998776074262) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 140748629000230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 127554691563656) (lf 783718703803252752) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344237589254090412032012) (lf 9298167918430513791028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291503) (lf 1130537660042870852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2885804043) (lf 1144003925214478352) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 7379472335485979164702) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 9372062994310682837068) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672231) (lf 1071931485487300616) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14026940559) (lf 1116987276527599660) (lf 14026940559) (lf 14026940559)) (node (lf 1564827) (lf 1008906383364194358) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (node (lf 141304358969569) (lf 936830091722686484) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819095695) (lf 1144019869408149568) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943860034904130) (lf 112161729380396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 90170355810340) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 140753863868472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 7315365933) (lf 7822203192758487072784) (lf 7315365933) (lf 7315365933)) (node (lf 8707800064226900869260) (lf 9150593966940080570422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 138005219033158) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787531) (lf 954852741804097566) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 9150404802561591132190) (lf 134702322573461) (lf 134702322573461)) (node (lf 991329) (lf 139654889193596) (lf 991329) (lf 991329)) (node (lf 8121131113) (lf 1153056753664835592) (lf 8121131113) (lf 8121131113))) (node (node (lf 1220629) (lf 11677319203) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 954875282463555660) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 1044920335231418382) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 1153035863883120662) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 7822230230848925761582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598311524) (lf 1130537657895387172) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 140753058463814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 9371810759746200797200) (lf 3154436111) (lf 3154436111)) (node (lf 44535388905489) (lf 8265096213702441074752) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9961376916589078724614) (lf 95668787241006) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633258007) (lf 9298167906335885885470) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 85221278531592) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 1153012773467504652) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327059) (lf 1135006073083625524) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309039) (lf 6641611587432091074604) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1130511268542185492) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 936838887815823396) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565637) (lf 1117009268907638868) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028805) (lf 9298059828740921819182) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129196200) (lf 1071947981182058534) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342661) (lf 9076897093423981297774) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 17046683715) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 17181139000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110510650499205) (lf 954870333050617872) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362444817) (lf 9298275985030361579536) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 139651399532616) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 1130538762775740532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1140973577) (lf 900827139401121836) (lf 1140973577) (lf 1140973577)) (node (lf 1405189058732695604) (lf 900815594260594734) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16980386013) (lf 698140415009931276) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 1153012773601722382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 156134677839884) (lf 1144021519950659638) (lf 156134677839884) (lf 156134677839884)) (node (lf 17248559293) (lf 7822284272944942678060) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 1044920335768289302) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1153052357631524902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 954855489643642896) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 7527136373262611120182) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 140754334285892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 7379481342685233922078) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 138552693194836) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323383) (lf 8560172030501967134728) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14026940553) (lf 1144021519279570988) (lf 14026940553) (lf 14026940553)) (node (lf 2056371) (lf 1144014372185554998) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 9076861015148939018260) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1581215) (lf 954873085252239432) (lf 1581215) (lf 1581215)) (node (lf 97926681115943859833552900) (lf 116559775957036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 90170355925028) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 8560226106682844512324) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 7379508356586416799760) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845521) (lf 138550679928886) (lf 16040845521) (lf 16040845521)) (node (lf 2007157) (lf 1044949473161969744) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 10603487262) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675319574692) (lf 8265006123018195828766) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967241) (lf 698136016694919176) (lf 8120967241) (lf 8120967241)) (node (lf 141303956300021) (lf 8707529812508821061644) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 5704425477) (lf 1116988376039227438) (lf 5704425477) (lf 5704425477)) (node (lf 12953559221) (lf 14228455508) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 1130534357884059662) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1153055655092715542) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 13690830915) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899528773) (lf 7822239238048180518958) (lf 4899528773) (lf 4899528773)) (node (lf 1621361843598295112) (lf 140754334023716) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3350935) (lf 140753863868486) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 878296495001272336) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 109960827043856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791027728) (lf 9371900858127027437632) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 134706483601589) (lf 1130538761970434152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96216999387271) (lf 109962438402120) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1044920334828765192) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 7674728317161321299980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546515) (lf 864791194952532022) (lf 10671546515) (lf 10671546515)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130531059751780372) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1107975676206039076) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 116559910174766) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 140748629696550) (lf 7315742795) (lf 7315742795)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 1117015865977405536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 9298167915131978907694) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 16844898360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205138888510980100) (lf 819744752043212816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 9150503874056812068880) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399313) (lf 136352327729216) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205941) (lf 1130537662727225452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671480971) (lf 1597608) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 810742502201393196) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 1153035863212032012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488019) (lf 1008906383028650038) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 9150395803058917769260) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 9002947946860493013028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 7084261372214724771856) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 9150485879449511854132) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413930598572) (lf 1130517868833275972) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490069641) (lf 9664225296) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 954855490583167006) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 1152999579059339272) (lf 8523800691) (lf 8523800691))) (node (node (lf 5435957261) (lf 1008900880973791267) (lf 5435957261) (lf 5435957261)) (node (lf 1564861) (lf 954862088324022324) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 882790748511567884) (lf 794719) (lf 794719)) (node (lf 9445881521099734106302) (lf 9076870019049658892302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 1008911876090232867) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 17180442680) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 109963377180726) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718383) (lf 129752774836294) (lf 17114718383) (lf 17114718383))) (node (node (lf 5167489035) (lf 819744752982736926) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 138553498501216) (lf 581655) (lf 581655)) (node (lf 1144050661371723958) (lf 8560226073697495678984) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1135012670488936512) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 747682759824424974) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171569856) (lf 7674584207470803320854) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1843393) (lf 1135017065582231619) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 9150593961442522431532) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 9076861041537218084932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 100065222246416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059750981774) (lf 9150485886046581620800) (lf 122059750981774) (lf 122059750981774)) (node (lf 66528305913909) (lf 1130534362313244752) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401546) (lf 1134996726899245086) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 140754200477940) (lf 738667309400621068) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117110136283283) (lf 900827139937992756) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 1144037461929738336) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 90164651556900) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1144026466477916236) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 7822284274044454305838) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899561) (lf 137999849930790) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 9076861061328427384936) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 100616656707719) (lf 16644333688) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249731208) (lf 139649654702126) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429645) (lf 138004547862584) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731907719) (lf 900799095143686160) (lf 9731907719) (lf 9731907719)) (node (lf 1071952929991475342) (lf 9371900831738748370960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229187940496) (lf 9372062987713613070400) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 140753327317100) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222791) (lf 783720904101576748) (lf 11745222791) (lf 11745222791)) (node (lf 1107986125593821334) (lf 918828893258481708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 1130538755527983112) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 1153055654421626892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659209) (lf 12214362166) (lf 10134659209) (lf 10134659209)) (node (lf 12819226783) (lf 7527091331768779194412) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1130493676490096662) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 1153051257985663012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 9150296708473952649232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 116560312827956) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 1130533261996294212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1138699) (lf 1134996725959720976) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 1134999475678314526) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 138552156323916) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 1153011673687425032) (lf 8523800631) (lf 8523800631))) (node (node (lf 114908697059469) (lf 11544059948) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056381) (lf 1144013272673927220) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 936833944040112140) (lf 778271) (lf 778271)) (node (lf 141304359002361) (lf 738671707447132180) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777367054) (lf 12885450816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 1108015258624950328) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 94567664025616) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 112162400469046) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 134150821412934) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167751181) (lf 900827138461597726) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 7822239229252087496734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 696393) (lf 9372081019704308629600) (lf 696393) (lf 696393)) (node (lf 8121147497) (lf 9076861008551869251592) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161207443) (lf 954858789453594670) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 1117002670025932872) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 85221681184782) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 140747555143702) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 954875282128011340) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 139649520484396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1130534359360454692) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 1044949469739221062) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 3154468903) (lf 105562780467216) (lf 3154468903) (lf 3154468903)) (node (lf 130856783528078) (lf 112163071557696) (lf 130856783528078) (lf 130856783528078)) (node (lf 112434528969722038816768052) (lf 1062977065811017832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 17043571204107) (lf 1144021518340046878) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 137997836550152) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 1153011673955860492) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592303) (lf 1135043456814514296) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 85222083723284) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 882795691616272420) (lf 3326217) (lf 3326217))) (node (node (lf 125905424130181) (lf 14227767363) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416069) (lf 9371810776238875213870) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425576) (lf 1130531060959739942) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227973) (lf 9076897092324469669996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 100067638165556) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 138005084799032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004103) (lf 918841536031588368) (lf 13490004103) (lf 13490004103)) (node (lf 4362461229) (lf 136349106503696) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618382004) (lf 1130538762373087342) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 1135001675372658732) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024093) (lf 698136016963354636) (lf 1024093) (lf 1024093)) (node (lf 2089087) (lf 738668408912248846) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 1135007169977540662) (lf 1302683) (lf 1302683)) (node (lf 4362575929) (lf 9150404810258172526636) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1153035864956862502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 819747500822282256) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 136351522422836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1648378493627318318) (lf 1107993270875504708) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5033287691) (lf 1143993478645571600) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 9372081008709192351820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672183) (lf 140746615619592) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9731940489) (lf 1135001675037114412) (lf 9731940489) (lf 9731940489)) (node (lf 2056383) (lf 12215189558) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 1130533258238197772) (lf 2089183) (lf 2089183)) (node (lf 141304358969537) (lf 140747420925972) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14966579343) (lf 1144019866924638272) (lf 14966579343) (lf 14966579343)) (node (lf 97926090784102505085681668) (lf 9150503889449974857772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 137999715598372) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 936856480001867844) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 95667175669776) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 9298167919530025418806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 17181139014) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835723) (lf 954849988058832926) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 9371765731446508404766) (lf 134702859460773) (lf 134702859460773)) (node (lf 991305) (lf 9372081032898448162936) (lf 991305) (lf 991305)) (node (lf 66528306077753) (lf 6051198665889813790732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3556941843) (lf 11678277678) (lf 3556941843) (lf 3556941843)) (node (lf 499757) (lf 1008918477992099916) (lf 499757) (lf 499757)) (node (lf 942183) (lf 1130531059349127182) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 1153049058022850582) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 8264952088618760306734) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 1107975678689460260) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440955) (lf 1108015258624950342) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 92369916657680) (lf 11208302727) (lf 11208302727)) (node (lf 7449468967) (lf 7527172381168909221904) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395921) (lf 116561118134336) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641320629) (lf 1099005862830047336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961448974183116652550) (lf 98967322124340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 9371954882630858309662) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 137997836664840) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 936825693676175372) (lf 2056435) (lf 2056435))) (node (node (lf 2080563219) (lf 1135006070465912884) (lf 2080563219) (lf 2080563219)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 85222083837972) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 1044925280483328036) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 1135023662652096579) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899512329) (lf 112161863598126) (lf 4899512329) (lf 4899512329)) (node (lf 1117020815994978472) (lf 1130537658029604902) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 17047249022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 9150449850652492824628) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 17181925432) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342520453) (lf 1008895936393117712) (lf 11342520453) (lf 11342520453)) (node (lf 1369129474180087824) (lf 9372062961325334003728) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6241820693) (lf 9298276015816687157320) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 918828892922937388) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 1008901985317683246) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 738675560435449868) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 140747018272782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 156136825323532) (lf 900827140743299136) (lf 156136825323532) (lf 156136825323532)) (node (lf 140750441922748) (lf 8265006130714777223212) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 9076897053841562697766) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 11275468816) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 114359611818054) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 8264925058224903012382) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 139652204838996) (lf 680007) (lf 680007)) (node (lf 1144050661371822310) (lf 1153029265873731592) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 936828446616682632) (lf 810743601377476654) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1400987) (lf 918839888374759488) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 140747891376140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224555201) (lf 1153055654958497812) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1843359) (lf 13422362659) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 9150539918246993887276) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 137999715713060) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 9002947964452679057476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 139650191573046) (lf 16040730767) (lf 16040730767)) (node (lf 68727329415253) (lf 1130531063778312272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574676) (lf 105563719991326) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778333) (lf 698139315229851656) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 6051207673089068548108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 5704687637) (lf 5704687637)) (node (lf 12953559213) (lf 1135023665605214292) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 1098963530759962638) (lf 876611) (lf 876611)) (node (lf 3514795) (lf 747687701855387684) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927599370608674) (lf 13691805772) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259987013) (lf 100067235512366) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 137999849816102) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 140753998102598) (lf 3375425) (lf 3375425)))) (node (node (node (lf 747680011046158471) (lf 783715955024183312) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 61026049810471) (lf 9150485859658302554128) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 123158187999296) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 140754334580840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 109964250382408) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730988573316399126) (lf 9298275992726942973982) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 1130531058946473992) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 1153029266142167052) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 1062934734143586324) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 140748494782500) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 15033172003) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 9298113871936450363438) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 140754334040102) (lf 7315742763) (lf 7315742763)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p37201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea48b08f630d8a45961839163898e3d1a8b0c1cd0b86081c8afc2e70d891e7e7ba8f830f3e3d8c8aec0650116456e3b791458fba1ffc87a479f9eea019404584c51f121db440a87b90b920754040879f1e32131c7a38307044209b48ad812d0546095c774479f9eea019404584c51f121d9c42c87ed0b9207541d1808101da45647a38307043e08847c2915b027e1e7c7b880390776128c8a2479f860e17240ea83a90b3e014c1e983d10a3e03540178147029e12dc36f879ea2b717240ea8307043e08847c28a7f1f171b847c55159898e3dd28abd13f0111455642b91538eca02228a8c8150f51453e2bc8648a29b17648a5d0f32293431c4155147806a45160c68f30a28709dc10251418e0e189c89ec5790d2544c61d0859509420eea7c2c209081a104c2f58ead07b23dd489e8f851eea01942638f472282022404580312262047478c81b1050945062dd8065227f1dbc3ee87ff21e544f62628f890d861c8c7c54285822a047478c910305120a1488e844f087e098c232835f0a66072289dc123010544e632785a90b0544de25183baa01f0ea4807513580720222899c04f2205449e17b9126a26300dc0198ee8a25f4484032912d906644ae0448311902a1db2187c30f06620c4285cc1cb2171449e0e69126a2531e943bbc8530eed449e2db806d040d0b960f5816f05c30b9419482e0a24b1bc4294837f0e3a448e80181aaa0bf0e4482f469d8806167c2f646978836119a317c69d0ad61a5a315c62f0ad218aa890c5b50bb1447e2d681fc895712ac281511d8172038288dc64f0b521a5288cc3890611445e2c0802ea22b1694227862e906b1f7441a511390ae1fdc87941e1839600f412c81e0a20b193c88246c78172044a072c0b901c91b0e36185730d8d44462e78220a21f0e0c831510d8752146428d83d4a21721c43edc3250fd21f6a884c2fd220f21b43e4c8550f9144162e587230d81440e05c80e2a203066c07150ff892a196a426c859109943f60eb823f005d43ee3918648a1a343cc868808aa1ab019486a50f985e2081a87bc0210b0543d62e190f387460f5a878c79b10a3210c42850ef855a0d12876c32d067e0982875c1d50b9a160a874c20721cf1f9c3b250e58a66119a871c0870f2f1e5c870c8590ecd437e41787b790a61eda86ec5d721b7081486cc7e710551ece42b87b2a1af431c40350d587460f5c869c08721a31fdc42b8764a19f08f414550cd9c2e0b146c350cb8c8e044c23350c98b8a17ba1dcc3a10771431e42b87f6a18b13bc2808452a1870bc459850c18396078237ec6ef0df91bfe37783550dfd42ee37b90baa17f0e842c583f1077142f63b98798a177194428150b9858a163402081e2a16f162c1fa85d8a16b0c6c3d088570f9542ce347871081d714ec1c9872a81cf039c00a80eaa163147c1df8452a15f0e1c37a86b10e6e1ca2270c68b0cf2160a21cc3590c261c0a21bc43709c210e2856c6f30a421a0438a50ab870e1caa854c4a503411c4e2918712a14f108437c85370c761cac1998606a14b1bcc38887130c9e168c2c1475580ae0f3a3a9c0110eaa1d4a851c6f50d621ca4278865aa14314fc38f909f90ce205a84ec3910e59426e2cf83cca133168411285f0a12f16c42ed50958b1a0782849c38d0e4d12b625484ad0a05414629e81c8817b02f414281128017002c0009050a1230ad41a2508f8a3e115a846c6890dd1422e156830aa11341ec3e6472d8dea1cb23e7c8430f9d42161d49084a10f0ea40e98059005d42161ea847f07a5420e28f85028ef721643bd483f90ae20fa840c35d039135766ae8d5b0a0541fe83d882ca0fb16b402c83d08fe720543f9507b90b21e5a3cfc64f0d891d763ae879e817f066c05f50518b16176482383ba8f1741443c550798a36106c2408452a0ef0b4c2d586530d3541d60f3802ea0d341a43c550738c620a423b1c78b0ec641c640b853ea0df1bd411085cd0b9e1cb2836c5cf043d41ae0ea8220a0d321a440b506782ca05ac01750658222418e11e8290a0c3147c25a5053a0a614fa82fc6f50a6e191c395505d8a36122c229505b8fde1dce42987728efb210c3be483b90a620ea82cc6f30e25415e42c87eca0ab1e0440c505390ba2062828c86910b5413e3f988150f3941362918458a0970d7c81650498bd610523c1c7c110aa1e0a393c6f50e4d411e3f688591059411633283550e01410e3e0885510c1410611e828ca07f171c2f6503d847a18840f482628bef159c36045f58bea159c2fb503b84c20d140ed82a5059940e63af8862a06f0304304902ca06b05bc1e484bca067219c42d502786a6409a818c339052940be0eb81d9068940b611e8266a05729f414e8baaa0531bcc1b386230e2940463779010a04f1bbc28b86650e01409680983988f5b1f843c0c85f0f011d463a887ad0475408e0f2836304c140861d583ad0a05407e448888d005d40761e4802ea037055432e84b6a0330ab480bc23d06c60d1280ac5170341404e42e87e0a023145c380500f8b520f4a806c7950fcf215c3d047618ec21f9a410c75110421592805c147005d40260f5823090bb217c42e50078fbe4016434878aa00721bc3c8c81d0f21219e4348866a00303041334fff86c6098a7fec86710d21f7a3afc75f0f0d3fee285834d03413fe6295837103553fde303833f0a05) (ReplayFast.packedGroup 6 0x4672412c05f1d59208e0319146903b01b47b4481b875244e225ec071097920560e5909488731bbc21c48138de642ca408c51f20691c16377870483bf072c0ef41dd839607720f1c1cb03c50ed61d083b4876f0e841db43bd87420ef2100c1cd040108160e6820484070734101471b8de21c6a390c6f10e411c76378871c8e331bc438c480f8dde4112380c6ef0e011c0e37787028e3f1bc438f480d87ea44da3f4c6dd22e51e4e3f487928f131fa43c447d5903a1f523eec81d10351d663ee87588edf1f743b747bb902a1eea3adc8150eb51ff640a87fc900b2124402414590aa05123e0c8550f811ef642f87bc8f5f217c3d747d790d21f5a3e2c8690f891de642187789017214c405477190b21dc220cc85708311d3e42b874e8acb20a42b24803904e1592400c8250ac91f66411856489cb204c27247d7901a13923eac81109c91ef640784e48833200420c47bb90061062192c7d906491ec63eb83248f5f1f5419242ab8f7a0aaa3bcc7bb055508ee3d7823a8eb31ec411d41458ef20512008c75900211d5e3ab80108e9f1d3c008475b8eb600428dac5790c4d46060359180a2c301c48b0511f83a6447a87fc6f721fd07862c981e0a1eb01c487a47138de61c4a3aac3a90ea942ae37a90aaa1370ea484d50998b92426205ec07b0179054e0cc81528cb71bdc32d47258dea1c92394c6f50e511cae37a872a843b075410e421b83aa086a0fec1d303f907ee0e981fa83ef074c0fb41f983a607e21e7c3a9079d0f561d483d48c0f1be430347118de61c42387c6f30e1d1c36379870c8573076415c449b875a126a0dcc19703711c563798714a0230d6c80843d187520f421e6c3a9079941b603e906c9f0714dc7c140eb8dea03aa83ec3a920f940a62919028a36711141e851b186720ccc18551af82fa00ba8d4c3f5235109ae3a586810e910996132832b04d546b605880f6a26f010c89b51ab8c02189278cc5a51e3140661c490188f0f1e1c192881d0fb11eae3ee87aaa1b7073484b827721b5468e20d8456a2c7172c8d150dd839a09dc86e4f759eea458c0c881b6a353010c85b9047226d41b60ea830720d9469e8a585d6a34b106c23251378742162c89b50bb88421892257d0bb0a06053c24d44ab895e12aa1ddc3a10775081e0e68206a3471c8c35f51a1822e021a888c07d03aa0c1c88851738b4645ca8cfc5b521e546762c486d52241466e01a8088a2b704240175143839a450a756c5b7228d1fde2c585b10bad06de0db8f7487af16d48a541b79d5a01940db83ed0b6a0e8c3fb83d6906b1dbc41a85d6a13b20d43b74f838c8e42723fbc1b707da16d43fe87f7102a215c41987650112022c8ad8f832333161c2eb5197a1c202223b6c08304ae1db415188150f711e863d088570eca020a8cac11d0105464e28f84b6a14314a4850483990b220e28bcc41b0a0545c62cf846d844e17c2234c46909e611b28b3c2f1216a087a8b2c0f70eeb215c3ba484190a621027b8c2570b2210cc6e041b79eea06dc1f58ead098e3dc2423c6370f561f7442347d390d21f4c19251598bce160a798c1cd023a09d404590e7040106de79881b6a2a30504251804302c1451e0e69166a28b14cc2a54f638c9e1afa798cf751e6201d48b14f478b360232798cead1eea01747a3807d1ec60634798803522a912f61779160897312e427484bc9f1301c48a2821e9e8f45647a341b7836e3e2475643d387520f4a87cd0f31f1703dc3bb87fa9f1345647b84f878b8e17ba7c0c33905151fb63f6885900e245e27b8c1911e8d1ece3d987a08f3f029c52041b79f0206dc3cf4f698aaa153417782069e330ea402991649dd312943374dc3883611aa10fc1cd21f106de7ba821f1f163e247b48065036e463c7b191710ff937062fd8614843f087c7ba42218aea15dc017421f843e3e242658f47228e0882142d1510ff9088610f8f8900ca08848c741b783aa019408a8dc31b8204740918f191dd202e48c787f710ae1d948c88031007200d47b88f3107523e1c017844d087e052c28181b7050a1b1a8c8c0650111463e2df90f2a2cb113c1e8515b82463ba401c80351ee23cc42278f86843f3dd410f8f6300c6456c0318089098e451c7a35145a28a1eaa8aad0f5044345543fb421f9eea07542e3822122ca087a8c6c5bb0c6d46062dd90f29f0f013c08a811d22063c627c2c04f01c5088603285c7010208847b8840d007217b4044859d0ece3e1c42c87ed226108860ea85c70b3e17b47c2916504411e7e8c0879ea31717242f751898f42215c3b2808aa30f1ac42c151858a6e1cb2182c7070e890c0618083050689460e2a690d4a3033dd4032854d21a145fe0ea821ea2fb1d9c042517ba1c202128bcc7f921e945de032915b010945d60e6806321f3170487c408d8c0218a2045c08b000202328b4c3a100720eea3cfc79f22d23d8a8b8c2f1102a1ea48b0479f9f021e7c7ba84c522e11e7e7c085c903aa3dd43cf859b010245d410f82211f0a17b28bac4c522ca3e228a0d1410e0e08f4811862ea27b44f431251738c9e1c1c34951719f163e228b7c7810f1945b61228344a1c343843f6516b807244c23cfc79f1f0145860e685c3040d43a60e682ef21d2022a3cfcf750f3e45847b45169a2ba3dd28b3c2750409458636580650da61b640458f891f0e1db42e3864f102a)) (q (ReplayFast.packedGroup 6 0x11ec4058768a2cb42a4767811d1fd6488c78492430062000c01b80391f1a3f1c2d091650eca022c1ec83fd10523f828b2d0a91d9e047413d805f22c9490e9118f0921523b3c08e8feb00be490c3b290c71fae47d48c0523d858e48f2922c59d0dc617b2911d0a91d9e04747f5827b00be00cc0589223248742a40418ecea483109491fc599077148f62cb81e2a47716ec91cc3e121e546f62cc91bca46f16ec019812521a948d60b682de883b10743035233855a0c32844d089063546ee8dd8160a463128c8f7522fa3ba1d928fad0a91d9e47d41f080531f8d48b63718ff2a45742a41fe8ecea453167c7e35227885e11ea912c7fd21e5488e8b28764a44301f48ea521f8066045c90f51f5a1523b3c1ec83e707c247d290fc05f21a6460290ec3e50bad486e0349212a43347747cc5217807a0944860404380860b140f152158f9e0c72036c06d05de081a909c0b102324372908c5ab03f5483e02283df03c641fc890520d855a0e24186520b86c640b2904c0dd08a9481e2d081f8a40b451c86c90b6a40747cc2ee5201a0f620b42eb51ff808a16648fd82c50fea1d740f151fd80e2170c8a151fb89460eea8fcd1df0bad47de1fa91eea3eb3f847e3859f105147ce36d8faea3e30acc18651ef8b32430482783ba9f173e2c7eb51d58b9216848bf821d03f640640fc51c98b5a07ea854d0a91fad471e2d681f8a2a3010c1d08141002245428ddc77d0f3542a60c88f8b898e3d6222dc0632335115622a84eb08b53dde2e1807104ee1eaa549ca93099a2a2a7b3d1d70836139c2324f178b6a0f9487987fb218e202c41591c89e230a242e6906a9dcf0a24854479fa3764112236c46d1e2e11b40c884c71e2111f6339858288db3dd40908191032611b405080a70f3e11f41138077080e11a47b49137096a22a45448ee70846119c29984cd15213d26212862488fb3dd4090847c8eef01ac8c0827b1f1511f63bb847d0322131c7a4477788da102c234847d0f3e1734035846d07b216d487987fb0eee01341d480770156064c0c8821d04da03dc05791371dcd3d1615682da905f0ad487f447d88da0f647ba8f771ece04842ee882f101611f40538f7f1eea048423680ab032606447a284cd08d23da489b91d5147a458c25b514d848a160a86bc4f109f211aa82dd0d721e53df627b850108cd3dee2da858b22993de629c81b89ec3411421791c69e97477c8d9479f8f3e06447a54f418b2202c401f825701a2416c1dc479f88da0f640c88f4108da3dd47be81911ef20f647b08f451ef604847bf91d50dc21e7a7bcc3d91ef23d062638f409ef33d847b383d91ef147b62e291eb8b3617ba7bccf791eed3d9e7bb86db1ecd471e8e3847aa3d3106c22851e7871a0d128f2c51d0e19478e7b49144a3c31f5c3bf4f7d815611b27bdd0db1ece1b643698f7b1efa3dfc8b184689efb01a48598f7c9ef33ab43f38f78a2c7193c36e9162a3bf20ac8eed0c721e9206e300881aa1af435c23d51db82ce054a8b9c5890dae1762822c03f22e51e962ca83ba8a9f21543d2854f2089472623d85d7084a47223abc75701ed476602691c58b3e0f4286ec27521b911b60c8846d1e953cbe36d85dc88db3cbc2368137238947262c283d0a29343cc8a485dca38b3dd40908a7c9e833d0403490b31e8942561778284a06b05ec5324f2f9eea425423680471eea064c81a859f07a63cbc1e84f6f844e01dc0564f438b8e1b7c7b14f2f8a3e3dd481a8191238a11a489b84b723924752796c17b14cd3b9e0ea85cd22fe00bc15981529dbf15341dc47578eee1d5a649c4b509f2114a236c1931eea11b484a81911ed244dc25a91d703263b7c2638f6f1dce324c7974edf9dbe3d0c7968c93885e128c64951d78836114a53cc4a314f1475626384c91ef9471e40587ee88db06442368f4b9e22131c78b446d809a3d2c2cf83d107a60ea40c984690b8a11b48e34f4b809a064c7a58f69226e14cc34b917187a20f3c2d484b69ef320ac2eec5dd0a9a176a7a5d171009a06447ba84691ef2475c0908a7b098e01ac7a4919f0ff61ddc0358edf0162131407a8f4d1e9644943918a829ef3064c7a28ee71e5e019c08d80b11ef2050401d91d523af02945a651d59116223c3ab880b08f5174e41585d2a3a716948d151d18962403a8e7c17b189147362e285f0a37f064c25b5171a37e47342e49170a39b46fc026859f07a20f4c1d48193238d472e29d81b8a39317142cf86df0bd9471e28f8469226e106c34b85c5096e115c29b86010bda192433a86810b06189c0eb8261064e0a2a8e2c3e31e89470e20f80bea38336f46df8502a37f40d47ba51bd885e0ee28ddd047236546e63ef83989d5b01a475651b78b6e08128d9c58b0bad46762da90f321ae11f2142d0f5050a45828b9c42f217d4506376864f0dd51eae3d590f49ef3109421784311ede3de489cc5a507a144de27884f908cd44be1c4830aa2530b9c36450dd81ee44a410250db80d642ce87a85c304ea1eae3ff87ab040942a62e6821ca12b0fbc1f18f6e9ed3139c7b445d58b0e1752837c5330d2d00463be8010a08b210431b503587f60f8c7bb4ff78db646a27b4c4eb08cd21a62d1914090bf142c85444afa04212ba42cc5cf0d7d215e1f6912e90ab16dc86e48538b6e436a424c1d520dd210e37c8ff690530ea48d9482787d2) (q (ReplayFast.packedGroup 6 0x51e022923d209e44c20a2cee7029605142ed90a91d9e3a34744846308c2051c0188037007200d47c68fc71e7a168425583d2828f051c2ed81451fae42a4767845f1fc20f9c21f8fe6828f176c0a28ee71fae42a4767845f1fc20f9c21f814b028e1d9c3b2905720f6431c87a90f31f3215341128f8d1f5e485c01b923d2182078c7848fef048e0b1405c8f3d009e47447e38f59877210940744ee7887e052c0a3814521523b3c1ec8ee707523f5c7c587670eca41ec86390f521e63e642a684c703aa01ec1128f591f1a3ebc90b803703c63c2416280b900a6402c79e4fe78252021a7c5c14b1dce100c7f083d921523b3c798c12901153c8e2e182049dcf42a47678fc70072052c0a383d9087e05142ed845f1fc23f5c094808721aa1d9c2a685c320ae41ec1dc8f99084a10bc1128f091f1a3ebc05c90c10086091c79e804f01d1113690b812321c510fe854843f1d9d052e8548ecf029610fe0328fd682973f5c8548ecf1e4600c401c8fc7006a3cf40198f091dce3e340a381450bb642a47468e89046601ec05c83a903a600bc0a5816524be113421f84630a053c8e8548ecf1fce0fb42da913f1e453c4603d8f109e4742a40448ece9dcf42a47678fe71fae0fb42da8065006e455a3d8c0370246438c93047a78b6e16342eb41478f4e42a476781471f1a00dc2ed814505063e6403191530f623f5a745c5c50dc617ba412c5350e511ec641287a7a1523b3c7eb83ed1fce176c2e291ba828f176c8548ecf028e0f647eb83ed1fce17142d085f0828f051c7eb47a58072465c8984147a1523b3c0a38f3d006a176c0a282831f32018c8aa44bf894e1e920a3c5db097e42a4767814505063e6403187a7028e20943b287b1011120962ed8145050648623d8c03900663f1c78480b9210d12fe0a280791fae42a476784bf1fce0fb43d3c5db028a0a0c7cc8f59212a3eba25fc5db028a0a0c7cc8fd700f23d6400985a103f60aec7d784bd05de1e9c3e7831b0d964322141c07b1dcd09f62db86db216d05167d7814521523b3c791805f1f163e6413e8f5905de3cc213ec18d24d905160a291f51f8d081e3b287e7104907363b7808a828b05147848f2321523b3c1038fe724923f8408f922b0399081e8548ecf1e46100408e81cda4c63e2c7cc90a91d9e3c8c3b287e7039a20947f341cd8eca431c0a28f091f163e649248fe1245649c20a2d26d00ae3e2c7cc8f2321523b3c0a28fe70b6e07348e88fef0b12100436a8feb213a17620e6cf8b1f3242a476781451fce16dc79183d91fd61d943f3805f040e3ebc7c58f9924da0bbc0c68f58828b3c8c8548ecf022e00cc7c58f9900be3f5c2e183eb028a434c9164145a4da42a47678fd707d63e2c7cc85c30746167c7918117016200cc02b8155039a017c74583d1084a3fac3b387650ee21d4c3f380d1040a4584263835704fa0a0c15484bf028a1ec2939c03507ee47ea938d0f51fad49be16281dca4db3cf48548ecf1f163e6401a8f2300be047404187650fce451c2e18fd6a4ab16b492a4ff38b2e0b2c041879703c53e2e7f98f8aa40708940fd51f5a1520fdc7674ff3a3ea3f9c79185db0b9a01f47d7920322fe08947c68ff3058a063479e52538ca60ae27f9d0a91d9e00dc08e805f01061d9c83d923d1fde1d9486381e30a9a48b49228ff2a45b42a4767805f2459480e8548ecf23ea3f9c7d7807d1e4604742ed85cd00be3a3474482e72406494c7c685a123aa089401890c901061b2c3b587cf0635494e8548ecf00be00dc04187670eca1dac83d90c70f9e078c18d854d0b0a1b2c2f6922d87b2494a901d1f51fce3ebc2ed818d1e7a0b241628fef1f1a1674112922d219147d679191f5240549ae10e901922fd480e8548ecf023a022c1888833240549a61888082a4cf01542d582d903f5499608e90d4a48f04749235263a152022c76752618b1a485a92fc5ad00b20f5292ec2511465496e18888330bb949663f08398a45316d41f6803723e7163492851bba1523b3c1ec83e1245217c28d0c18d061945962c685b12402485a7f5c03300be468278bc0632285176e78b8311106646ec7f591651fce16c48f985da9e2f46ec78b8f0921523b3c92bc1230115495602c83d2a4a743cc7eb5251906a021a823d047077147d685484011d9d46ee8548ecf22ca10047f34f17a2ca3f9c8548ecf08023c5a8d3d1bb03c53c5e78b8fd6a0b720cc188808a9e2f3fac8b28fe70b6242a4767806520b6045487990d50ffa00c401c88331f8e47d47f084131e2d416e8548ecf00ca3fac8b28fe70b62416c0298fc70b16469a82dd0a91d9e01947f5905b1e4646043ff87fd0ede20cc044846923eb45947f390a91d9e00dc01c80351f1a3f1c79e85ad088a0f5425888271fdd416e05c90a91d9e01947f591651fce16c48fa80391f8e038c21284451fc204a482d524f8b62469a8fad1651fce42a476780651fd616c48ab5165a1523b3c8b281291fc2048c78492491f8e00e47eb91f51fd616ec0329156a49b444c3ca52498b3e100c4145165a1523b3c7eb83eb1fd63f5c8b28f771f3145969248fc71fd63f5c2dd90a91d9e45947468e8900f649347c6803721a9493602c91d4a497015c8e8482980a620a2924cfeb1fae16ec8548ecf248f00e486a51d5844a47528a1c5bd2285490e096911ca2cb45947915223810e) (ReplayFast.packedGroup 6 0x1164488804b065a0cfc13385fb107a44b46938cd90b22211c691821d0b9234ac69883e100ca493a972c433176944b612b8b12907b0154025819b0332421c01881eb225a095c41e8cf102464b946f082770b7a018c15187b304094b960cd8199210e089471485b10802466484e9256907b095c21985911ee22ddc5bf883d04ee1fcc1dc83bd02be35ac66f822507f235ea896c5fb0096066c0cc90871a4e33642c888471a46089469885b125c9211e13b85bd00c6211c1024911865a0cfc1338199066a066c48892e903a6076c84392f9005e4b9c97f8257225a34e4691828d04ee256a97fc4ef0a02116419f83351a6a3a047168e4725fe0a346f88277019e253297fc5bb007e088c1128d011cde048c1f08065010e4bf684e91b2a5cf0cb419f826725cd4ba6196833f04ce4894973c19903364bf2912d22525ce34d2912c25104ae37226aecd5d04f609d46fa4d5d8a0213dc27784fd1a8e09dc6ae51138336065c241811292230cb419f82670a02066419a84ef03364ba4912911305164bfc84392f908b224446918d171a4e34ac03490b307be0f84698822919b1244612b930312214bfe19a832d067e099c974911305164894280819909de066c980825725fe244401783a908b24c0e48f84331bc209d46a653019a46345c68f827504a6244297fc32d067e099c9128257125d4bf649892fea5f306640cd92f8a2274894196833f04ce4ba428084ef08be115c22f819903364bf412b891f25ea10c41d490871bd238fc0178f750b8601c42b781e107a21e541ec9112a5fb117c0cc819b25fa347c129891f25ea0ea497fc92f005d4bf622f81990336074c843802f25ea277a97dd0e7010d4be60fc81d30ada00ba97bc3710731247e0cc819b123e248c01752f5a5ea10c42168d26a5eb34bc2198e24a44b0cb419f826725d206640cd8df1244a00bc97a8e2d1c8e170c69a81d31b920944478803d0ade4bdc48f83d101960f6443d90d50152340297bcd3503a63724128850109de115c241845f10f604646ac52f5865a0cfc1338df103a6372469a82510a0213bc1d78e8d08b21e5448f87e7085e398472385c300e24bd2912c32d067e099c9748df11a6a140427783a908b238b4723803f0b8601c49128dc904a2166449190c1085e1e5473087e725eb451c22f8d58a44b37c472385c3075238b401f856d03f2489473782291a02048c1f090d4a44b37c472380710b860ea471683df0b164bac91280710b86066c0cb87a910663ab4102921d1ab209b473092f38266044a975c5d104654ba6280819909de066c0ea802f075215b422c92e91a6a38b4723803f25d637240fc8223044a3404737812325e30fe4977c5b521a94bae1d48e2d007e094449180cb25de39bc1d48e2d0b32094401f8e4711e6089c68083e125d54bbe43e8e47075238b41ef8815123a23cc3ce80a9062234040328086a5d34ba489652eda4022052975c06508994ba61298930a25b15b41d4912d04ae24c2896cd271a56347c2c881f90446089466c8d3100720fe403285b5225a175a488c19903362444487802ea5cf094c68f52e5833606648438d270062012c66c83f90bae4b8e419831125c302240328d2a902714841b28812a5bf033c0d152dd841208ca96dc16d03291f8e3e487e2a5b3075c0ea828aa5af14a4378850b0f794b0e16c92c2a5ab090c14852d387520eac22852d18cf61a342c152cf8ae6159c34c52cd8a164b127d7c3791f5d4b2e28592c52593415429f52c790ce40141bf92b5035a18c4076846ea58b0d5c06481a2a4c70cac193820b24c54b0e2d581fca583082c11552bf841e08aa149c647051f0a4c199828ea57b082418752bb84124ae68d8828ca56f0d8482c41af8a620dfc35781aea56b0dfc298871e8847108c05f51bb82aa46ea8a7c573229d442e37886a3054e442c38e41af82f61c8480181aea0e703b483952b38d6e1ca2958c32b064e0ca4104828d0e460c2a7d7c5291f5d10e62898438a08719ac82152af841600ba956c73b25571a0c38852a98c121c52953c42301f602fa952c215223148b6296922ca547197480852a186e61c7294fc86520154a761aa866b0e014a6e0f282af05b549c628e83670a6a1cc41c690590e521cac30c9270a51f03649475297847a040c3239296a53308f494bc39105214a56141830ea5270ab4948c1e505b54a3e069802ea51b03f40c5528b83ca08aa944c2ad05bd4a1e340927ca50b16941e952838faa218a940c5311f8d49fe25b84f908ad49f61b3873b0a3a1c42883d1070e3949ee0b684b6a4f307fc17d504386aa410c38052778f921e3a93ac5a907a149c62e590a4a4db125c0a9526381fa0a2a916c6a10e3948ae1ad85170c121c0a90cc1e523a247d63838262a3a3079416e51bb8cba0b7a8cbc07b005d46561bf871d200606b289fc5cb0d7d42a6060860904cd410e82182cea12b0ce413150898a1e198c380500b8cc640427f7d0330e013f9e3ea886e9f1b033c7c64fe187060a427ebc6af0e393f1e1bc8faf8d461c72160c2c10fa53e361d881a51f1a10da7cccf8d086906961a8850d019e057c0d24f8d900a1e127c5c2610482189279ec05722713c260b9869f06193b9e104828a9d9f16840fb4e8d8b32485a2edc5a10957012c0fc4463a47a0b1c84444618b3a3a2a21fc05f2329052e02187970115)))) (q (q (ReplayFast.packedGroup 6 0x415c83d81e12382421c710843307f20ee25c7c3110f7121168738fea8ed31da442287690a0213bc22b800712220cb419f82671c7e095c0408d6b174e2e3c2074d6b87fe390a5c7c0591b7a390c3dbd2610f3a0c4492b47698a0213bc22b800704ae2444196833f04ce2ed4032812308624bd472e805924523dd2003c123122200c43b48593242e1e7418887b7171e164c90b879d06221e643b9812304ae00c4041800701a221162188e3e8f6f1da42c992170f3a0c4404d891100621edc2268feb00ca117c6a747b78f6e164c90b879d0622048c0188845171f01940414845865a095c19f82671c9e076c19684ef067613f41fb8e2100ae0b8c6bb84b7059612945c047b78b26485c3ce83110f321dcc091825700621edc974484387d60ff471f47b78b2600c4196833f04ce10c43db805710860f64201844d00ca38fa421c4310b26485c3ce831104ae20dc92b83eb1c7d20de212909b0b8a1a749228689170a38741628d8a8f6f10cc2c985c50f6e491471d47b787b211340328e208ed3026c0918257122200c4196833f04ce14040cc84ef09fa066c3b487b71086421c02a85a103d611644228837086638046f0806301061d943f3821f1c6e193c36f84b50d3120de2e2832d09de2dfc5c79059248a0f646b78d6b1ae6018c41b4d6f89de13f48964b8f96fe13bc27e912d16fe0cd419d8d731ade36145db8695062a193c1858b8e9b0b17ac1fb8ba6908b13bc2808459065a13f438a84bb108a2dfc5dc8bb1171719ac0af8d84908b10cc7008e331ae60b245c24843810208aa41bc59122f60ee23dbc257065a0cfc1338b128ed3095c04d8911065a0cfc1338501033213bc19d819b108620dc3b4908700aa1684767845905be2c3c74584331c751da62e2821d04da45fc141812304ae0cb419d8d452606376c058876908c221143db82dd162a0a7c18c8b06906f026c2e2812304ae02044888031003613bc27e82251ee2351441b8f4101622e2c3b3877101a210942198db900ae167c201869d213643ac33a84b69ee3048c981876908be202c7ba8dbd08620f9c23d4f419086026c2e2812304ae020448880311a8a20dc0588b8b0ece1dc406884331b721a74422863f20d52e2e018843e908b1b2c091825700620b9c98187670ed61dc43e780d1086636e402b8d6706360b246ed86e31ba1210e42182251b69210e04d81230332066c1418db5210e42641ec8d491c0220f62198f40906f0cb419f82670a0213bc22b813f1eea10c452542a3894e0b2c5c0409b8136244401882a3106e1db4129859321821e5441f883d1a0a0134718483d84da17ec31b85bb19ea01347104837865a0cfc133826d0a0213bc1d78459107a21142fd884319b23dc441b883f231a33d2421c4ef0a020ebc22c804b244a210c68f48459a0a012c6e6483d8b2200c412990c10f2a1e6441f883b107a34e468288438866027c587483d8bf618dc7b88b8a8edb1db402c804d19c51db6678804b1b710a8e04d826d122200c43b69225107a164c86087950f3220fc3db82a304da048c69c85fb171618da3b6c09b04da24440cc819b210e1db40918d3925ce17ec69585bb00ca18dc87987fd10891db602a819b0332421c1368031108649cc3b692e79a4e0f846955273833606648439273010d210e0cd8199210e210a939c7670ed2415c3db82a304ae3c5e6938d190b2249ca421c0651a56392c12b82a30f6a20e47b88e20907b00c428084f709de13f49128d1f02460a8c3dc83112601026e41e809b1e2e210c6718123065a0cfc133891125ce48940cd819726061da43db880b16ee351408981351eea10c41fe847aa607048c018850109ee13bc27e9301810601948e04f178b26210c04d832d067e099c488883d25ce17ec912819b032e07843cc883b0f6e18545bb84311e2e33e45828cdc9e2f210c41e8123244a140427b8465065a0cfc1338a4f026a2dd628084f708dd2c1609a81129087026c196833f04ce244441e92e7244a13bc27b850109fa210c0188d1f19b2164c86087950fce2c1478b8d22960b17ec68f85930062430483d882d0f2a072c00c801b065a0cec5828d310b9241ac6928b751a4e0e845c588210c96160c2ce8d3b05ba0b1c5c24b8b8b7634aa5bacd251a3e072c00c801b065a0cec02b859f1a320b6c2c182c50c9624545ba88210b7218d469e86bb17152c162d884010bad026e196833f04ce244441e92e7244a026c68f8593009a17ec01890c10f3220ec30a92f525e6345c13d809f16094bce0cd819725e5026e27785011222013422c832d067e099c41e92e70bf648940cd81970136164c0f0879910761edc7b8861525ea2ddc9798d4c96ef09ec08c82a2813701340cd81971b7210cc5bb8b0f04f6026c0898d44a5ff026452552e7a44a14042778d391b9a4b9c97f8d05009a11649808e30a5ff4b9c69c8031024628cc0f087990f3a1dcc97f530188662c3a97fc3111a72048c97f8135087e356a97fd3011a714b9e2c98d39006207843ce83110fe64b9c0268d0502464bfa980ce6508624ba297fc08300ca392a974c0d1000e020a973cd39006238c421983b925ce027c68252e787c2392a41ec911065a0cfc1338501033213bc27e819b210e015422c883d1c6234e46c1843304ae2c3c0f58b7f225b057c25a8bb0908f172410e483d89de14040cd8199210e) (ReplayFast.packedGroup 6 0x1dd4863876708be355486a90f5016203d42ad8ded0ea644440bb8d9c906b17143f480070c020cb419f82610b4e45940e984f7066a13bc82e9251106a1ca4914909908fe189438886730d06160c00d9202906b13f42e2819b03320cb419f8261210e001c2d381d30c0213bc19d86e30966196c2c188352452117c84c8e99090e121445084cd113920d600d86e30b8a001c196833f04c2169c300872f0c4a2e2c8118834a4a313f427b85c50336066484385a70c020cd4277833b032e17bc2f6822503ce0794185847f0316189491487290e0e12cc0b88194a4530cfc19a864908be0a2a82ec5c50fd2001c196833f04c2169c0cd819903a641742f785ed03ce00bc22f84871d3222a282ec5c5000e1804196833f04c2169c8b2819b0332421c0e98501066a13bc27e81970dc21b7c1cf84b30e221894914802f1716408c2f8905d091a07225c5c19903f605c42f589bd13922e2c4b352298b8a079c41a47e98f62001c196833f04c2459466c8cfd0b8a169c3f48ce7044a17bc8c691f78dc234428c6d18d19e91fa63f48cf4a31b131468647e98b86131468687e91a2145960cd8199210e44b467a83dd19e144b61fb83eb1c411ec63d884010f620fa467a47b78b4a1eda88bc2891b6143e67108f171b7140769778e209ee304a40918d2e9e83347c6958f1780ca48a274cc11d0246345a70ac50109ee119242ac07110a9376e05881190eed1fa630085cb0e46117c3248cdd04da02c408c806b21f11ec6003833f03320cb40cd8f170f62336467885a5210e0984671926122ca41ec682882d0c02177436a8d091a221c1c31347b18f62376c3f48d269bb706640cd90870fd2347c01b92e30bb91fa692d92568f6f110c04647b1800e0cfc0cc832d03361b6c36a86cf1c02421c13087b10f6e38523d8cd3d1bae1ec40328e528f6f066c0cc908707521edc3f48d3f1bb61ec48b280631d311ede0cd8199210e3d0469f87b71bb53d0638385a5075206640cd86270c5615f480e4f179e2e1b6c7a08cea9bf33dc42e685cb1bf13dc674a85cf1be93d060038f170db63d0436786d50ece415c97e85b50072162c1dd8d8b893a362a7a0c0391a4a048c04380651c093c5e2c581991e8217648d4882d1066415c83d83111e2e336466f803f1d1a0eec8988ce3093a342402a82d902e13d062da85dd10660c4467a8f178072495c9704e998b46193c3f48e991bfa387630090ea9b17394c72b87e91c9d36162d28a4a9adf16cc36785d8949b06640cd857f222d292e22183d0922304f480f4837890a0722110c1990336088241ac47f0be11d3e28084f70b8a1192151c681096d001e4888031065a0cfc133850109de001c69a82a308b238b43a78d01009601249128dc91afe20d404e88371cc2102473784a323ed20de093842f149520d672388351ab220dc730842f07b62e9a41bc13307ba29240658ba6906b391c08c883507ba04f4524483581da3df23a7c007065a0cfc1338911054638b469a803102461d3c73792f11c8d1d3e71688351c5a20dc6e485a10e9e1d943b590c70f9e391c87a8df1044a17240fb917f0576383441ec2e706361b2c2f748379d1a1e741889257106b0f8472342a39a6a00c402c804d00ae48946e48d011afe0a8c3a7d25707d6391a151c76720f649bc706409b865a0cec6c2400792220cb419f82670a0213bc04d80070546095c41a804d08b21d3c04e883d0eda20dc71292f5024e292a41bc4091c5220dc710483d84ae4b923a7c4fd09de013402484b50a02116402582a304ae1d3c2198bb1107a38746bb483d865a0cec6b7474f89fa13bc0268049096a095c018876d1ae61d3c71292f5024e4bfa3a7c5930396095c710921707461e5409e845f1a9a02c408c806b149a05643a748378b2616d41f48d8a906b0cb419f82671222026c00382a304ae20d441e8cf51e2e10cc3b68cf10b26015c0f0907b105a20dc67e85b507d2175a41bc42509de13f484d8837096d3c5e003809b12220cb419f8267054620d441e8cf504ae00c470e876d03c21da63cc87730ed23a2e058811901a1387628084ef075e0f7422c8ba6907b244404d8007065a0cfc13382a3106a14042778e1d075e10cc22c883c9c3b0f643b68cf10b26100c67e8cf50b6a362e90081e0907b0f64488809b000e0cb419f8267054620d412b845f19ba046441e8d8a906b095c196833f04ce140427788349b170cb419d876d19e2076c02b8cdf078a36165d88d6f82be0b6c5bf483588ae33e42188bb48ed3117c66e42a3806214042778cd9009a012c02484591a4e489468f87691a620a8c41a92f51a32349c27784fd096a128c5d848358b8a10249228d3e8547346468f8d27065a13bc19d84fd1a760b8c25d82a28ed3164440a907b105a34ac1ef85b50bad001e0038d2b000e026c48887691a2e0fac018811d00ca021c3b3905720f635bc68f8593106935be0cc819b210e015478b476980621da46c28d3108be34bc1f38065010e43543b3854d0b8641ec6918283044a20d691290c11a3d1da6094845f1a5d001e04d89110062048c00387691ade20d46c2845f1aa93616032858707da16d4928483580ca048c01888351b0a38a402c8dc503c249a43ce4d8582460f8441e48358b0e0fb42da88351fd535be0188e431ade1d9c22f843f1a9d35be2c38501033213dc27784fd0336)) (q (ReplayFast.packedGroup 6 0x3146104bd582de1ec40428501033213bc0cd806500c637946de9087044a114c5a4c40d169126e60b78f7101150216280819909de066c6988cfd1cba390c0198f7107ce0e8c0328bd5010a09446e281d3210e114c2078e29137226ec062802f00aa35ec8be8c21a0ae1d4c0ac83b6810b34c467e8e5d1c863dc45ea806507ce00cc280819909de066c6758dc503a6421c229840f1c522e9c4dd802f00aa07c46bd8c2102be021487083b699d701941f3803307e52f5603283e7006606640cd842f1c52421c6e283f3a30611320fbc3f303ee3a325c7c54b073e0722582c531232929ee22986288fd3021c87391428f43018c3d09142854719cc32d86e10e2107de82791bc82df1ec40b78cfd1a62048c01981f71ce6390c2dd83eb21a905be0fb8007067e066419683350336166c0b7826103a6421c1518cd91a0a33c43f48cf514f6079c112802f19ce0a3413b83dd1bb6251c5828cdc94f717bc26291f71a191fa62e3918c85470a8c0fb8b748f6f348c6fa8de51bb6351a151c19b03320cb419f816f04c2421c89682a2877b00cc01c8d268547066c196833f02de098412380070b3607dc19a8197026a044c136828d0b92426411284850bde07241ca839f0dc20ef415147699c0a131470c43bd8246495c5c7829e854734ac2628d3c82df001c0fb82a302de0ef40918d271a7200e4695806507c216ec87987ff0ede4b821dec1f7000e0a8c0b783bd08fe166c19f83350ed20a3414885c90be217b410487b7026a44b48158a6c8f6f03b41968335032e0e7c3a08737026a44b45328a2914f62a0c29586af23291da60fb83bd22262dd234eca5714de170614b8a4e877b001c31584ef065a0ef4388819b0332166c314857b0afa00bc2b882a302de07dc2388609067e0cd427e869d0fd201543db81eb051a12ec3b485ed0e7a17046ae8bf316f22f645fb8f8d17f91da61ec8b051d321da241bce4f1d2646046af476981161d9c82b87691a4e45ac69d47698ed245ac7188e21243e35323b4ce4f1d26487c6af469d800e0ef40cd81990b3618a42bd857d005e00c4151816f0d3a0f643b48d1f1b72374492b90e122d51da63b488368d3b0cb41de80070546066c0cc859b0c5215ec2be802f0c5613bc388857102de07dc19f83350be217b411586e10e7a1704148869c906f2e1c045876720f648f47198e8d1a751da60918d271a4a051c69d43bd800e18ac1968335032e1c1c1de8769026a0e7c41b4b8b8b7643525c3cd251c0a38046da80650b321132582c19b032e121c0894769867e07dc19a8291000e166c31485710ed208746ae8b208ed307dc19a84f7000e18ac383872b1e860cfc0fb83350522001c315819b0332166c314857b0afa00bc2b882a30676065c3b448699a7a38dc7468dd68ed31a74185822b031601540ca469d866a0cec3f4906b2342016a1dec0070c561c1c0cd81990b3618a42bd857d005e00c42b882a302de07dc19f832d066a0cec2f686df073e0ef43f4805b0b820a448d0906a8b8344b409a902b18c90ef600382a302de07dc19f83350336065c1468b051d321a7474a8df51ab617041de469d9d3237f42de8d61077b017c41183bd0f5202c41888d2707ee021a1dec05f21b90a8e2cd84ef09fa110c2018f3d079a18a4315857105461a720b7c1f71a0a3364003833f066a1da4315816f19ce0a342de9113243633720b7c1f7000e166c66c87690c56189c2fc8571033606642be857b005e0ef46788b8708fe17c40cd8199000e166c313857d0af600bc2bc822500b63444371886902de1a525c3c425007e0874889822519ba338c058811904a2166490b90bd01a10ef66788d05170e109467a85bb077a08943db43bd99d634242ca803f07420cb419d8ce305ba072c12882c7242e2e243ca879d10421fcc32f83bc970f33c468485951a0a0cfc196833509de0cec27e8ce7051a09dc8898cdd00d22e1c02a8cdf09760b7c5c58cea970f339c6719217201a450a3b4ccf11a0a166c19f83350ed21fa4146859b0fd2339c13b8d110e0e33ac0e98cf109de13f468487b7170e01540f58cdf09762e2e25382c917a92e1e0cc819b12b600ba3dbc32d06763b3c3db92f88fd30cb419d85c9044a17bc76792f90d061ede02a82de8ed334142cd8ce30ed2109431485f90b3209440e583a11d1a1e5468887b7104216ec67a47b799d6338c196833b0e0e342416e864d058e343437086d9170d1da62cc92170b3200fc3ce87f307720f7467a41f7800e18043f487b71716166c0468627084a41740fb925119b2338c67882511d1a00f43b45251800e1edc8969250a4b700dc0198d1ea4a3001c2cd808d08fe001c300859b011a189c82e81d50b8a0cb4277833b09fa17b492887110dc2196c2c1845f09063a6444852518c4e19cc4e2858283ef171411281f6a0bb171419684f7066a13bc914847f0bda1cbc38886df0e512e2e00387e90f6e1ec46988cfd1c5200cc0918b8b1b8a16648b2905d089945961f08e42971733f48b28b8b20bb01947214b8b8b4e023421287b71c52021c3b390570772153486a8e42906b015496141f783a60cb419d92f903ee006c02a92d105bd1fa63d8833f065a09843f488351a6245940cd8199210e38a41d081230066417472180651716021c136876508be1dd48d68d54a0bb39ec2628e42971700cc03280870eca) (q (ReplayFast.packedGroup 6 0x274042850109ee028a1edc09d010a001c280833f09ee0cd42cd84090be217142e48283851a028e979846e813b02140518e1507b6027472e82270f61027604280a303aa1e9c1ed8e251a5e38540cc819b0b0a0a0c6a98119013a012c0178e3f07be21e405388fe813b0f6c69780a31c2a16141418d53023202140ea87a71c4a001c300850109de114c19f832d09fa09842aa83f3161e012404e8b0d076218a458885a30975161604280a303aa1e9c0038e150c0214042778453067e0664196819b0446098404f802f0ada18a21edc085014607543d385851476089c11183da8f3f027c01743db8f3e38a46e28e43085e00fc128859921820f6c82783b88f3f140427b84ef09fa291453b90450f3e1fd42da875d24c2470253bce211b7216d4930858d240129161f283f11c4128ee05187b11c2916160518e150b0a1ec61418f7c8b0b021405181d50f4e349c11382231a62349468f809f008a162c1f881991a5616d490e882d20ae41ec1dd81e32172127415d81711a31155669782511ee905be3d88d268147028c196833f0b0a09840b785551a5626e40938a4e9373140427b84ef09fa34ac12891c0929b355413a8dec923f36c413a8d44912f36c47568dc48f4f06640cd83a9009a00ba3a7c72f0e21028e28084f708ce225c196833f0b0a09840b78085000e140427787a7024e38543a7894d08a6028c1f283db1c51028e093891f013a04c453b80cf14910276051809d1476033c519491f8332066c48f494d8332066c026891f805e049c09888a48e9f001c196833f0b0a098404281990336166c3a78f47218a0134203802f0be223ce05288a48f4f06640cd8d231a3e23cc862804d005e1e9c698840707c627023d3c3e523be1e9a479c199033623cc69385a5009a00bc2be862891e7170c1ed8f771a723d1c7a58d30912f15ec196833f0b0a0984003856d0a0213bc1d48a7a8f6309446dc45858a0213dc233816f03360664843850109de114c0e98085009600bc2c287b11a4e348c1ed81310b8601c40cd8197022609b43d547b1833606640e9804b005e049c3d1c131115116160428d2b1c42049c21788970262379419f83350516353c13a894c82df38fc6f48d2f010a001c280833f065a13dc0cd819700e2170c0b781150232354c08984650c8a09b430087b104c23dd410287a30f5241ec3fe92611d1a485c87a8e5d1c4a16142cb83d90bda013494286270d0239a23d8c5c300e206640cd90870096389410287a90ffa43d41ec83df015a08a472e416f82de1556042850109ee04c423343f38332066c47888f3005d0a8e130862882df37a404281990336065c0b7811304da0a8c0e9804b115200ba151c5c300e234bc042833f03320cb40cd82611eea094443d887d040a00bc3d1804d20f63a34712416f9bd234bc042833f03320cb419a819b0516354c13a888110fe00bc02582611eea0944522409b858e2c1a042c16f013633e471f80650aaa3dc469787b1010a140427b846508ce0a8c8bb8de9123e0fcc7ba42a382de026c4218cf88137001c3d8816f010a140419f8199065a13dc0cd809b084a0a8c7b8855508ca119c7a38261210e44b448f89b9085e38845a4d1771bc126e669591771a4515560cc819b24b6421c1de42a3813610943d8816f010a001c280833f03320cb427b819b19b210bc678908704c2155204dc0070f6205bc042859b0a02066427b84ef0336026c66c8cf50546338c843845319e200fc1ed8e150c0218942338d110e0e34242ca83b90fd6431c87a8ce7123f089414142a3865a0cfc0ed82610136336412880070f6205bc042859b0332066c48f8cdf1c2a18047a38627218a0a8c1d48057005e08ac478491f82de140427b8465065a0cfc0ed826119b2094400387b102de02142cd85010332066c30085c51e8e189c86282a30752031485883c3005e249425288359a221c1c68440c5845617c204dc16f108605bc7b8809b1a5601940cc819b018a347c84383bd1a4e07de043876720ae460c1dc40c580ca00dc911409b8f6205bc04280070a020cfc19684ef006620d40ed81f704c2026c2298e211e8e48dc718409b82de031441a832d067e076c1308f711692247c5d38057078a026c4dc8d7696930ea4196833f03b609840b78f71000e1ec4042859b0332066c5a4802f03aa15f431389b90066379472b80630e0e11342cb8e4e96930cb419f81db04c200cc0b78f7100ae0f0c1e48ba9137235dc0af808b0f2e07724dcc03300ca0fca41ac16f0f6202140038501067e0cb427b84ef09fa20d413091c100ca00cc7b8859b246e021c6e687650c023d1c8638c20906b00cc0b78f71000e1ec40428501033213bc0cd908708a620d471089b9044a37947028063076f021c3b3876520ae1f9c1dc83b7043e16546c549b9833606648438b48906b05bc0198f7100ca434c0b78f710f620214032819b0332421c01989b9106a43d48798edf1bc120d60cd8199210e20d24dcc06522f520d62069098818b26e43b290c70ece0944123803302de001c3d880850b362f540629237106a37343008f471843189c86282a321ea36c2151c3a90b8a066419684ef067613f40cd81d521d600bc1e182a30bd920d61238501033213dc277819b210e114c2aacf4708c9031682b8251048e06640cd8dbd210e38841d083b90aaa165472788351aee) (ReplayFast.packedGroup 6 0x356421f8077248e340253bc43f000e29146808039149737c46808e4700ba170c2638da100f2356408e92fb104529160038075146726ec723443f87ba391a003c007023e398409d843f1c8d1fae0298445220110fe21f8e6f023e39844b384451c5a0f7c08f8e6112ce11147168425087e39bc3f58d01032226ee2638da08fd7162c2da80390fd60ee24b3c33f065a066c07180e700a2098a3f5c0650fd615568639238887f047c7308007087e34042aa8966887f10fc08f8e61000e49247168e4707c22d3221fc11f1cc2001c9248e2d007226ec6bf8a331b92166470680430f2a1e748638311087e356422f8e471d02019491d4a33823e39849248e2d007228ca4ddc11f1cc249247168039067e0cb402789bb04c628ce1128df100c6391c1f091549377066c070848301d11fb63f6923e92cf04e402380ac8aab0cfc196819b045202141318139008e038208fc11f0aaa34d44b38471067e0cb413181371375047e5198d591a02017c08f89671b9200dc1fe80870ece1d94706907b218e48f47428e4721aa46042df8e811d12458c7474a3d84c626ea51dc599008a438c8604a3392ce155469a8471067e0cb4131812d13771404277819b01ce0384029845092cf155469a84710a020664277819b00a226ec6f88a331476421c71684512202391c08a89670256340401c9176947711c428084f708ce01cc68089bb1be2391c519812922b928ce1f18e46937711c428084f7137601ec23349bb88e2140427b84670aaa34d40cd805108e213bc2808199210e114448dc12d2201155606089bb1ab228cc48d8d01024a26ec6ac84710182001c03181ff00f21552519cdf100f6021248dc9bb1ab2030448d49bb81da259e2388f7c923b14c40d6491b80e6001a488c3e71ad521f672584c71b49215628b835b0e051ece0bd86af1b551ec680383988f4f065c0e443e587ca46723cfc39503911db67a08d308b0b022c84e91988aab37c46d08e471c1a39842e183e721d10fce13b8bde814702140518cdd050701e467084c719e9028e0518cf482df0c241778b1a802300440b040a3810a05bc673807d014505be04285c319b202c404e805d21b9027604e816f0232047466c416f810a05bc68b80791a56131c68e416f813a048c66e8123013a021467a807902460274051c4c719c10276042807500e602742638d2b0232353a04ecd1d0232350a042c09d010a05bc00381330156028a0b7c007010a027409980a3065a0cfc0b7826103ce08840f481d3149a0a0c30d85830452088c0f28335067613f40cb8191032641841ed8309137a233c4b3897f02be05ec6b1416f800e021404e8133014606640cd816f03a6012c1118229005e0fcc19a833b032e06441ed8309123a233c4bf80c902f634721f9c1330332066c09e83db203d05be0038085013a04cc0518199033616141f9816f027a21ec43e879e87e70fcc01f8085013a001c099858505061db43d384251d1a09443cc87731d1615523d3c50109ee13bc27e83dd23811db60cc84fd033604f480f8a49009205bc128906114f2359a2c2c3f3000e021404e8133014606640cd81190b0a1db4128891b123a1e7a3b6c33f03320cd40cd8d4525e6117c14681d5013e2714017458587e604642aac085013a001c09980a30b0a35340c881930aa9161619f833525e6117c146822707b515560038085013a04cc27e828320c20f746bb84a307b6001c042809d0266028c19a833b044e0c246cc89b91c0a37941778b9087e7001c042809d0266349c68f83f307ba34aa1f9cd27032634948ff8d18850702740038085050604cc04f80a287b70fcc1fa83da87e738841f48e2887b70f7472142838332066c141856d0ade00ba141c007010a027409980a3067e0664196819b07b600bc2bd828304520a8a141c19b03320f6c017857b000e18a41f9819b03320f6c0178007010a027409980a30a020cfc19684f7066a091c13082230b0a15547108de10b6a01c414181331bc2117c9098d4c8b0b37b472185c300e2161422f92131aa91616280833f09ee0cd41414555867e0cd42aa828d25e635744a383df1bca353c7258ead0f662dda2aac45f0aaa0f7c6f28d4f0b6e486a2aac199033626ec065891087e7066c0cc83db005e15ec0038085013a04cc051833f065a349c695862904c2088c1148d231a6234942db807107be162c42a8d3908be345c36d920487b7001c19f832d03a615f415141338b4a01342028a4a81470274042833f065a0cd405181d303aa0984478813304a20f6c979845f05190f6e0ea8d23066a4b6468b827511e904ce0e98d1f019e0324480848310ed028e196833f010a04cc0258261014602741ed8049006204f41f98d191ae6094493083f514661e7406587f3247d0fce27e84ef009212d402583f302de0fd425180a116950fce196833b1622057c16d8b0687b70124025808109de13f43b68d1f1ace04f425a84a31622032451e41338332066c483802e8147021409987a7014504ce1ed8d31067e0cb40e9801904c2371412883f281470f6c71480a31a62021404e845f1aaa046427784fd027a064c25a8d7b09462a22051c3db1c5234c404e808509de13f405181331c8615540c984b51af60f742518b4b019611fc5aa455587b634c4042833f03320cb40cd8879005e012c130925d1b89028e19f83350522))))) (q (q (q (ReplayFast.packedGroup 6 0x44a3f4c051009e014c07381150fd21d9c04547e9800e41ec3f48d731b7216340f186290596168c71947e9a0ae001c9778d77097e393c2d18628840f1d7440a400381ea000c08a80070252081c03285b50fd23994225855501ce00c402882471b9a493440a47e98b6a001c3f480f72202039c018805300a2091c6dc858d25d91fa62da806522961fda103c0071c9638fc22585550fd6039c01880511c42091c6de87f720fe2052001c0f5040e075400192ef1c9616c43f487fba0b61fda3f4c0070332066c71083a900a600bc3b6805d23e51dde12380e88eeb03dc0cd877501c603a4097825f1ee903de225844f1c49000e0ea80070332066c0008031000600e401b80350fd21db43bb877500f600bc1d490f91ae6097c96180f71c651db628084f709de13f40cd91c10eda38823f4c19b1c621db46e64775833635346a2876d889e153e12f80e8840f1db42db80f50a9e392c103803121a9081e2a78063000e066c70a844b0aaa03a4097825f1ab6373401b8207010d153e2db806304ee153c8a1476d81ea02040038de51e2e36c41198a3281ef162492740f5810a03d403d807901ee37941ffc4c71b2103de04280f500f603dc55e83ff00f2017404e85b70eda00cc68e90e91a491db6042805d013a021c3b287e7236e09dc042807910f90ffe042805d013a34c46f68e7300661fa207bc0f508be021407a807b013a0ffc07b8e431a6237b4019917681ef0ffc04e918901ea0ffc3b680070c02021403c805d0042008c04e832d09de1dd42da90d521e60ef401987fb0b4a34bc07b880b0b962b648528f4908f51dd607a83ff0eda001c042807900f637946cc91271ca6172c56c8e568edb021407e809d0102104c53e43ff922239741f68e3e81ef34742658d3c81eb021402e8023013a001c3b685a71372390c6a78d2b016200cc1ff8feb0ece1d943b887e70eea3ab46f2807d1b3203d407b826d04f6392c30085cd21d62c4410786010a0213dc8a78467174e1894241847f20692e9e300802100460cb42778b5596362b648524b1b89ee0cd419d84fd0cb61c1c3944b11800e169c04280230c0243ac2e680210026027419d84fd03f607e410d824701a2453c21286bb0c4a4b4432d43ff87fe38fc1ec83f914f238824dcc08500ba02744dc85b507da4342587c58b077126e6042805d013a34c46aa803307d6021c3b287e71372367403e8ded0b86208a4dcc0071aaa34c404283eb1bb639cc300809d00ba00cc04387650eea02c43b685a70042008c040832d09de05cc265807f1cf6173487589b904da2b6485286010a0213dc324862508ce11fc35d8483206a03d256cc60121f526e61f5805d0066021c3b2877523591db6042805d013a496c55e80870ece41ec3b68e43137220546de476d8eda027492d8abd25de0214040822f042601f404e805d24b6001c55e80870ece41ec0108dc51a6235546ce8e8d089a376c2658e290b2e39cc73d881b903639da55ec3eb0802390a55acd45230237323b6cf7d21da027451f876d1626033c2418b5894f7414c3814a79888641f253bcde904ea354a532c47f08cd292e19f833500f60a4410d4a3380a228ca522c3a903aa14040cc84f709de13f40cd8057005e470403e84c71b1928ce2d3825f03f126ee2638de4908b04dc04780848ab7004c02380848aab112c880411f82560212024c50109ee01cc2334007800e047c73088451a02391c2048e6f0ab638b42aa8dc90b320f640249057105a448436d8e0c8093001c08f8e61108a340472384091cde156c71685551b92166402283d903320eec8fd849d1afe01240b882bb1c1a1b6c90748459466391c032855b1c5a15546e48599008a001c1ec818d1afe47ec870919a8aab156c716800707b2047c73085551cde10246808e470072019442289bb24ce089452280889377047c73080070aaa39bc2048d011c8e01941ec8d7f137608948cd8a45a45e37c24ddc5551cde391c42289bb0b4213147c38e8893771b7c445c4c5028921162aa8e6f000e047c7308e47081234041ec855b1c5a3a148b587f50ede019489a45558aaa34047238845031e26ea422c8451d0a1b542ad8e2d1c8e16d44454845800e15546808e470b6a156c7168e0d0db62114445d1a91afd211605592668aab391c2da80650ab638b401c800707b2454c032855b0aaa38b22adc11f1cc2156c69a813b0fd5156e08f8e61000e101468080331c8e01942018e6f0b6a0f648ab443f8b2e0b2c8d34007887e001c4228da100ea156a422c4c71c8d156e72383eb1a0110fe21f8e2d000e004c08f8e61067e0cb40cb8a451a02211403d807d1ab2391c6d0888b022a04ec1338d3500663fac05887671496082c2ad8abd156a0a5c0e18ad894972c348e392248ab70e8c02e81770ea6156c86a488b800e211472383a300fa368403d8d59148a340421f8e2d00ba047c73081970fd634d401981171fd602c4514888b14721d9c107875302ea2992422ca451a0210fc7168007023e39844228d59026a1fac69a8033149521166f88a451a0210fc716811f1cc2391c2e188450fd634d4019811721a9211608f8e61027634d44228822887f001c53b80771a0200e403d8d59023a391c21f805d00260cfc196819b010e1d9c82b907b14f215342da83b91cde109484c8dc904c64304074922494f3001c53b8e4700f6) (ReplayFast.packedGroup 6 0x1d942628d3d0b8e1f9c0038003043602142638d1d1a7e01e403e84bf0f6d0ef60038001000603dc10d80370072140427b83bd1b72113c3bb9100877b001c000800301ee00e40cd825f036e03a4070844f1bc2436c0968d4c843700dc01c819b02960ef46dc844b0a9d03de03280030002001c0cd821b01ee1fb40a5844b0aaa04bc0748115048e097c0438765218e2ad451d8d4d230238c23f6c0f71c2906de1128a3281ef086c00380010b3613dc30088370c4a189c212844b089e091c12f80dd036e1a5c0fb883d025237a43f680f6907b019451d8b4883ef066c0cb828900f6044a0dbc065010206dc6dc812903ed20de001821b000e20dc28084f702761dda41bc19b01c6188c0704823804643da40dc5c50c0215fc2c08a4d07fe1fdc10384870aa90ffe300832d09de2c6c39190a48437021400380010006208c10d85bb00f201ec04e917707fd16ee04280210b36171401186010b06140419f84f7066a16ec145864908ce11fc5d386248b770214010859b0b8a008c3008583067613f42dd91ed1036196c33b8673240643b4313481b8042166c2e280230c02160c19684ef0d621b8410390a508fe18922ddc50109ee08948768a651e8d086e032809d010e1dac3e78765218e1f9c00180070002166c19f833510360a443db85c921aa15342dd8d39089a2ad4112920304360aec41e8e109047021400080070fee38540038001010a1fdc032809d010e1d943f380030b36052c40d87b70b9201940438765218e426455a876720f617b45c3923d106e1b7c26288688f6f1edc6ae8f2290370274042807b22ee43542dd8df48fef0084011859b067e0cd430085c50b0617c42f687f70c92081c22f820b05151fde27b8335067613f43588729248a196a103c50109ee081c3244777825a119a2dfc3b9209e430225fc50109ee2b64103c10f08cd052e2018d8481b310943bb400380260214028804f00a600c400180d9097e052c03287f7040e16fc04480430eca431c55a45bf9c6216fc6a642078026021402780311b06081c5c547f79c2235242dfc5bb24c9010e021912b0f39052e7108d771b7a353c7028599023a052a25fc00700060364009808500a2013c02980310a0213dc09684650896039c12384bf00ca02243b3876520f6431c879854d0b7643046e644bf9c4235dc9188dbc81b3004c04280532259000e009808500a644b400380011036172427b85010026021440a82890b36119c225808d01b21fdc1238051009e014c01888970ece41ec0018d731b7249bc7004003800e000440d85c909ee14040098085102a0a2400d859b08ce112c04680d90fee091c3188051009e014c0188003023a12fc1034003800628ec6de4003800e021c86a87670a9a16fc82b907b218236e40018d669037208c009808500a2014c018800700020cfc19a8de11b62379403283e11036171443e88151bd20a2c0818129010e28ec3b3824720ae4904073481b802602140298de11bca0f840188df5103616ec9328d469047004c04280530002001c0ff8063225a208c43e881b1aba225c3b287e7228608142e18e4a912f00c4044487d8026021430085c52452191c40a482380260214029912d03fe014400380010b360204411840d0b8a03123d5c5c30f55208e0ff80310026206c4118d4f1eee356a411c063023a021c3b287e7218e450c87a8e4a90370cfc19a828d010a066c0cb8e15025e044a40ac0190036166c19684ef0c02160c3248b5501eb189406f86268087166402140018002100400080f5000e0f6478c91651c511fa609d85548eeb074c028802e8003000407a87751c5200e4003819b1c86019440a8dc504be014407487e9084a07da40ac0650eea38a401c80070b3220540278d7b10360454094811d1cba3554225845f01ce39cc12385bb249a430240dc59900ca00e4043876720ae47ea40ac7751c52166401c800703361fa40438a3b0ece091c82b8f588fd3045409485551cb91dd6003819903360ea4029844f1e3203a4880824704be04546e280370eea37b40ea802f1c86017403d807d010e35546ce87670eca41ec86390c12302132c2cb8e731cf637e440d4775806e04540408063010e1d9c3b2907b0fce43042a688231aaa04bc20944bfa4623512103c11d1a81000e25f8002839b07343fa40039b9a375c6e886010c9e168c875400181ea02040038003040e00040188039006e00d43b685b50eea11c409487e9089e43e46b9825f258638cc70087f9a29645ca3f4c19b01d2097c3fc8db88eeb001c0cd80f70eea03a412f8db91ace16941ea84b1148a374444b90d9104d081e040800703361fa443e8815022a038c2aa80e11372091c12f87f5040e06da40ac87d0fd24bbc40a49b9884a2c3c07b4815800e066c71f844b0aaa04bc0748d4f048e097c02f8dbd010e1e5c40a487d8fd204a443e8767010e0174032891180be1fdc0968d4e90fb04a4003850109ee13bc27e819b20ae41ec43e901d217e1094074824704be205497791c090fb11c404080070ff3104c78c47e9800e1804009805300a221f43f4842501b61fe482b8b0f1c4203dc6dc81291e2d21f602880130102140427b84ef09fa091c06c87f920f620548e092ef023a04a46a2845f036d1fe63fb87670ff2021c08e8129233e353c22f8e3e8fef066c0cb806500c6017c6f28d4f0512)) (q (ReplayFast.packedGroup 6 0x45aa16ac53910d108862d38220823f0b5408f4ab580b2471a2edc2290bb529de20391d894cb016488f4a4d8722190c10690409497145496f4a458a2a0e643d692de947741f478c8260946b152424749bb8a62216c8028867035a26e613d92b493230dfc38e494d86b6145c3c0885d034246ec808491f86ca05b434782de9237082488c49118a5a3f5a44bc535071a1ca2440c41b090211aa43ec511258921e6298900510ce06ac179871c877b14541de4869871e04440dc48578d1212da422d1d308a5210e15787aa907b1d3482f48378a3612042a548358a760e4c3968183252a0a0a008c0b10076004240dd09f0e3920561c48ee68fef14ec1c987288fe71a2493d47ed83060e2c18447e98d061c3a3dbc3390652079413147ab851a0a4405c91968eef0d8c84a82dc8eeb0d8c0f2909523a11db61a790888e4b145c0d145bb8c821ad4392455b8836120422b45558346153e3c488650e0513de3118712897f18ec2c143ff8ec606b21dec0cb03450bde35a918685070e4c8e5422180a2097c0fe42078b4638720fbc0390b16022442b876720ae13441dd41b7825a44ca0a4c0370b1a215a097c4a50596058208fc14924a503de0cc819b0ee9036616581e281471a04388400380f2062a000c00101b23df2000c001000633d4000800301ee33f400380a307d216d43f48053040d03de00380d9067e0cd407b82910c020a2c00080030146112c2cd81b724923d1c3128ce319e233d4123804507ba47bc250883481ef036400080030146001c08f80f70b922dd440a87e881ef03645ba8001000633f408f80f70146001c22580d919ba173467a821d00d60fa42da90f30ffa20cc4138d090b46023412f8234823f000400180d919ba339c0348cf5023e33f41f490b2823f000400180d919ba339c0348cf50146492467883dd216503de00180010146001c00987e881b3000400182830002000c051819701b21b1c13680f719f2047c6738cf507c60eda08fc0f701b207dc70a40f781b2000400180a3000e112c2aa87eb01ce00c4027805119ea33c41238cdf19c60f7491840d98002000c09680a28093012471f83ef1c4101261ee83e31c49000e422855b000e06640cd800307b2012404280d9220203842dd8425089e091c09781d5005e12fc08f822701ee21e2097c55b0336012404280e1048e001c880844f084a16ec00183d9032e04bc363826d077a086c1ff412f809202142ad80070b76000c1ec9101089e066c0708247084a036419f8199066a0a2c07b812f123e21fc440802e825f000c1ec80070ab601240429101089e0bda07bc12f043603da024c09700070124042809d066a01dc19f8073051608840018007129a13dc04a8a3889ef0f6c09983fb14ed088604a8a348007012404280070fee000a024c55b000e03642dd8f190092088403b807308da0bdc1ed85c516e90bde0cd80e1048e4404212821b0a9d0126003855b1e32036417b8049097f4404003819b01c2091c21285bb07b612fc6e28e290437166410d40498ab6001c06c804885ef156c00380d905ee1fdc70a42f7800e156c06c91010336038431085ed1ede066419a833b032e0bdc01784f70dc20c2c0c587770e6e1db23bbc19703320cd419d830b031613dc0e487350edb065c47189910f66287a27bc32d09ee0cd42778197171d0bde19684f7066a13bc0cb8b8f000e066c07091010c4217b40cc83350676065c370830b0316263417b8d990baf13146d542f793760bbc17b8e188b7f0374312411f8a0213dc08f81f708c916ee0cd825f01c1153e7108de121b6353225fc19b01c6109407082470a02066427b84ef09fa065c25f802f0a9e162c10d91c11eea16d490e882b115203dc36391dd222e11922a7c50109ee065c7108db90b6a16342eb88a9105604bc8ee86c71bc20a2423244bf832e07547be86c704da0ef42c6821b07ff38841db8de0877b140427b84ef09fa47046d883b780e21eaa10dc0450b7d081e6788207000204ec05142078b16001c225855501ce00c40278051048e337c671808723de1e7483d84a70fe620b468485d90b461b2c6888707008a166491f83bb084a127489e412f9c4a04846a640f79eea04846a240d982721552043c0450b324302001c50109ee01cc2374001800e000c0438001225a052c4214087800e000400182070436052c07b8e2101b2021404e805d010e1d943f3812f00f637948a1845f1c9504be27b80f709de140427e80070002000c103814b1c420364695821b013a021402e80870ece41ec74691c10ed61f3c3b287e70b3612fc72591431bca17241129203149617bc15d82e70d960c6c70240d9800e066c2258555025e03a408a8d4f04be017c06c8dbc840f140427b846501ee001c0008207076e06dc6de85c903aa000c2cd8601077a38841d4844f0b06206c31243bd9c7e04a406c805d12210ede07b8e3f0252081c00180070336379403183bd03b6097c3b680e90072381421283b6877b03dc6f280631c7e04a41038003000e36f406c8e21089e246c7be40d9806e021c3b39057033628ec06c923e840f03dc042809d1c7e0ef402e80210046001c000859b1a5600cc04387650fce3df403d8de52286392c30085c50c4a160c1ff8206897f02142dd87f6877b1094042805d013a03dc6958033244503de00083bd01ee00cc032809d0116) (q (ReplayFast.packedGroup 6 0x3634170912d204545960f283630f6e098c3bb82db048219ec3468193045608d42e4882320d5458e0f2836306620ccc1c082db2432408c27b912da25a064c11550bf86c607c485f515d8b9a19228adc733073d455e29b872b0e5218ec69f4e938d3e05cc74951558196067a8a9c35b0779453e31892b4a29b0b6c8a5d13d0f12219495151478d422c1289ec15522670d6c80a512d9f0a007483581930b9208d26bbcd770b0544ae3718742a13b427463f512386fe14c489192b4a24f0b842cd81930469447e3508c54a22f191c7c185cf1ab543a680290e8a0070dfc8014e6586b63992889c2ad06113b56795811d1da9434606090d08aab0d6c28b8554a203219438250fb832208aa87ccdab1ef139a66638e6916c143de27384eb08dd43c63c681aaa1db106c2374e6983ca0d8c1ad8e6916aa0b6c32e8155202240e480a4e698a2e0d6c19c87b72046182473450bb88ce1a5c85d50e98a2e0d6c1b1877f10b6405439292a30e06055406082df0c120ce413350e78b8e1cb2871c63108d143862e386c0a1bb0d6c80a8789253d12fe29b85bb097e1caa86cc52f06fe24440bd9122a1ab0df491650d382aa0652868c75f0e4943162f582309cc30d6c73050bf808e0982801c23d0516410407686312006247285ec217051942ce0c982daa15300bc06b8624a1431bdc2c1509d872a3512801d00325693e361c88f8ca0bb1adc3fb505389423e92354c51308621c0a2e9c6a90d5a20842e94ce3855a392c80c86f719c5413e28f927e9e2f43c433748498a760e4c4244e6f869e1c026a2cd471e2e1bcc7378da11a8a1824311834d0002329c80c83bd208b314c81ac77f10ce2442815c4ef2552000280fc18d05a9407628881a089bf137c0d14ce3855a40641c486f919c5401e3448ff382da0b82134c36304d20b6a7f5c1e504c93f5e397905e9f1b190c31e8d6a9ef71a1c0f682e09ee31c549688f59848a35da7a5c4210c76181a7a4c36524313d067c18d5b0b9e0a32737ce6f1a8d3cf60f582da9e4707ac1704ee78722190c14685cf1a8539be6d08e6f1dce045478b8b611a8a33245028a4d0c32187c1c887a71ad53c5e7378cc69b3b2f1443e8cb8909321246ce8d429e231a3c6734f098e0e0b82773c6f50de6333a76fc2090fd93b3e0b482da9d5b0d341de4ca9877a32a2737ce6f1a8d137e26f871c9d3317ac3764e959a6221c2723ce471725210e198833910853a4e89189909d1f264478481aa9d1b13a427c84589c2305b41578e109d13064414181c89d0b07646b94e6f9b4208f41a78e6e9c870dcc7214e81831e08aa73bd2b520e62472739cdc9039139be5b08d452046182428b8e6981821552732c85d0f02145c3928703018218249054d7b8c8e35ea730c85d0f020d8c28b894d0e4a1c0c19c90a89cbb1be412083449c970d8c0f9868705b9391e5e39281156d35562988d549c87216c4328e3790f234c2719c181235d10de30484369c631adc6cc4e2d99e22f12714c19305c1386633b82de9c2b07cc34382e09c2305f49364dab821a36aa706c1e50459381608a81c89c03145c3814dfd854a1f4a69acd35107937e61bd81ac9beb043c8ad4df183320abc80b4ded8a2e0d6c6f081a09b17042c6c54de983e205a41704de581e60dec6934de1a07240426e8cdd116c531361de8c4c9bb707c48814dd780fa08726e8c3171669373619c828c9b93060c16a4d498a3e35226e2c2e1156a12e26ded007035936e60b981949b6b0dbc1b88abe9b630d8c19c82d104c136ae083802e90934444424807b050536962f592069b430a6c6014d9d9e22212403e81b89b3314dc3944d9186720cac19f8d5e9b1b0ce419582dc9b1704140174d85831a0b7a6c1c2dd05be01540fc4d7f940228142c14d7b872241926bbc4210c0d35ce157802e9ad70d8c80b902f0562160a67ec51f077e33f4259454f86b2145c2a78cf09a7f1af469f4d5b851a356c1484d6784860a526b1c3910dea1af435d8d5fa05e45341a24d5d86e20db45684d5b80f645fa6acc2b10689355607981ac99470ef46514d538ad6159c3624d4f875611925abc3bd16ad353602983d48cab19542c14d49877e11426a3c29d178935161b1829b16c2300c0f28cd89a8714ec1c9872c9a83190c2c14d3f8d76160a69ec495096534ee120841c9a7311fc22a4d358d6e3e0a698c761073134be8088d2b82aa197425c4d278a5e06b2692c3710359348e3c083bc9a3f11fc8584d1d88fe468a68cc63d0839345e1c583449a1305ec682c52f035534061df8cf899fb13e42284cf982da12e2678c517258933ae15681830619339e1df84b899c7160c35982170615337e1568b5484d30ce413446b38d661ae42c14cdd83ca08d266cc23d04c530860208ff297ab1bc485041f787be07da097c041025d0f9609083e49753018c0444ba787d646422ccc599241d2e3e2da921c971708949104b8787be3dea422c41b108903662cb80d88b830a6c2e04b75812a4afa5aac36323a1116e200845a969301049374b1b808a47ba588c069228d0aae0e882aa8ef307443bc423b839e08ea3acc1cf0eb11d460e787508f770e943dd4419874a106256cc35714952646298899092230de448848818a66220241bc533106d1fa61b287e88e4b0d6c39245bb8a6e16ea2adc51b0ab52af60388f228a1f143c94e486987ee) (ReplayFast.packedGroup 6 0x1a0437652458d021c3282ec72f20b9292e15387871495490629086989b3336646634287841220541478339050d48ee2f58232a4630e2410492310f2221bc4c892b50d3e18c495c523186fe14c448e81ab237703b48bec1731b9b491440a41a9835205cc95e891b0e4637326cccbc52476366408a879e9c630e347184d99a47636648be8c7f19e21e2443291bb246e48c28ddc299180545f68be8c7f18060e0c678877f06b646ea6cccd992481491619c891a9b3331fc678878910ca48c41c686b70e6e3662920ccf10efe48ec8be8af118060e2490d8cc89d9f0d6c767523f8566246a91dc1bd1a8d48e612487d2a46348c46ce52378e6e417a884c3790d5e44244885231a04e331241ac6b7106948a610a828aa44b0acc1a252238b4207ea910c67521fd487e3239298a43b064c20a521ba00a219c74783391ced472611e8f7110d61e3473b519d86b6145c377878d0f22217438190110c120b0c1338237064946568f784f9216145b6342867513ad449e1659010a23f1a14376510186a614440af81a0a087145c0af9042a13b1f84826c36d07313dc61ad85170f0221747b84e7786fe39da684c3771a1140de1ad85170efe216c7b8c725206e1c0a7a1c38f1b213cf62e386c89ddb01648e44ecf8f02217480a8e478592404217ec17b0a5e0bf493b81aa9c5b167434a478387060e7a167c783059d36760ae8c309b0b1a142c14d458a2e0d6c88087249a83099c131805124213476013801901c513ce27984529777014402782da8ce319c488f8c588ce31abc3528ccc8cdb46543ef45518ce215443364bb38a72108c810802e93af18f46a04843a06a210a0aec15d2139249e1b2801b25a2236e16f805505b905768ce8d8502ba0956399905e82bb46741c18d8506ca2d840ae82ad123608240c8818d06164b747a182de82bb332408a8d45233a36141b28b61070606f41cf873d02ba1c1c7918255124e1bcc3048001205e275c19c82af11b6472a4ebd19d1b0a0d945b08383037a0e7c39e815d0e0e3c8c3798609000240bc16f8345031a064c0b1824313ae236e46d90d91311275e0178df51257082c03f49278c1200041c18e2d1e7a24b488e8d591c3a0a2a12ac1ed224d05766648d8524260d94379919d1a8a057406089d7013a148c81787150d1a249c00d81dd067224aa0aecd85233a351408a815d0a4609540ec8339083624ac1d4904d125b00a400d80e092570d9438a868d0cf640d4146820d1ee109566c283650a461c5434692130de646746a2811503ba0954493c523083634741e9904c84ab3cf4070819b068907760f58ece82bb361490983650de646746a282bb022a039c04e902f04aa24b44958927156e2e4c5e38bb31c8e2eec351851510d62c143c080ed01e203bc8aa815902ba1d6c3ce81dd1b3a0ce415791cb052207ac79191051dd936766c283650de604546a280e7013a40bc8ce914f22d9095608a8d4501ce3614909919d24363be412a8c5315e236740c4877ea437314c5788d9d10f30de443c877ea2db36141b2919d1a8a24b455b8b93178e2ecc72386a30a2a21ac582878101da45540aa82df233e19ec968903522d94866298837f0355484e1b2868f0a421c52907c37f10f148160c99202923b0dfc48e5203a3a2012c16d4d678aea172c6b3802ea403184c65351fb8a76044432390ec9a8f351c63f51f78c6203b414751f38af215c436251ef877e41828f6c5a30c4d477e2e786c4a3bb3a5438f42878e460a1a8ecc2430845474e0eb81d50519474616d919f03f1472e6fa828b08464aba8e3c5a70c4d46f67ac8582a377314c66491b783122bc28b6c20d051d453e37c916c850f0a1c18550358c7e19142c14e2da37638b2740c5710c4d0626433914f0de20ddc8028867123a0bd407681890fa538b61c1835d223a3cf41484189846e0a420c3c189030e00ba6c8c11105aa46b403e828a9b0b42748ce8d4506ba38b41568b61123636448db865d1b0936461c182ad04120c2c48d835d073e24b481a87430dea1c8c35d86bd051a36440f68e81233d40d61c182ad04120c2c48d835d073e1b7437082df031e08ca716cd45206a46f48db8cc718a63314716865d0cc61bbc1ac854f0efe32e4126835d037a05b457882df06ee37f28decd45178940d61ae919d07060e7c39b8d45198e332462990351c590bd61bc853113220bd40d54d598dee35628ddc04f00a20b8279ec339048603840278f3ca36f378466351ad85220a2c2e6917e8e9f0d94341874e93af03240658bb293ab27544eb802e9d1f14c41bf900510ce3a3a8d3c44b08c946861c692b2a33f0b6c2d582de836706cc2574d17855a345a8cecd45232f45f4601519590ce2642791c1691e454646029911ca3131adc1865187a02640428c1c51f08a146062e786c0a2fb0a645e24de19bc233c2880c789220145ee1bd837d15ed45de27d84ed096945ae3bf837d200a35528b2c53b2041439e2e290e6a2c71eb41cc512d80e601dc1454f858a724082734c185254935167348d451cd231fa169c33905a6098a734ce6906c604545b081e5225a0e0c11e839f2432408c13182b10c3e188c38382e1036e3e14148828b00523872896c3631cd22d840f2811522c60e7c89682ad16aa0b6c90c867b0d1a09040c69113042235fa896ce6916c204541b19163073e07948b286230e0e)))) (q (q (ReplayFast.packedGroup 6 0x49e4820409d86a63314332902710c61d7c62687250182027418a86fe805b30b40168ccb062a315a016d03d149a08f437a815d206e401461188630ebe1c94060809d205a098481783450c36079c0168ae50b05308e8138c22985b331c11e86f5185a199481388630ebe1c94060809d0dfd30b681b900518472bcc6848c549767191c21149a99a8e21846bd80ba90c302ec1c38d4713521ccc3e0c35f073d1bfe1aa903b04ce1f0430488610dfd2d5e3048264935326a46ce4b298a6e160c69f86410e5926a605d8d47037a331c1af87bf18062bc4662902710b640146f247c381be09823dfc3870e6e0e7a0edcf710fc102ee6648d4718da08f40ae80bb16520d4c0ed87bf15521f0c5a1874716ae1dfc3c087e109be0e2459a8989862641323e1c7bf1552351c0ae8b2906a608f41c1874716ae137c3bf47bf871e351c11e8dc91b211d1e1b386231a8240a20edc0bb18da351c08a8b6503b60724554870987060d7c8e441db81762d9463681bd02ba2ca45a18373254a37244888b348177076c05d8e048ca7194c60d92771829194e329927724e5194e64083151881112615a830a888f08241c49002884708241c49040823f0dcc8ee40bb817631b46a381db023e0d9c088823d102a1d2416a819118a61b0c3e140bb98da351c32981db023e0d9c1c7823d0176111c0f38dc913520a2c1068225089215fc21187be888f351c636811f0176194c1b3832f071e065c11e82651352418c1458601041614e416a819102fa063411a85e721761894221844700b62eca05dc653065e0ca412e8edf0175194e1c7811125b102ee08880ba88931d2436486ea817708f41c7828b0416065c08a853905aa06440be818d046a17ac05d865301c600bc34b84492041194e0ae811501be014c24791371ed212d46518c308177035c05d929c823f351c636823d0ca609840f481d3023e0e3c0cb81db02ba1d2c6e487090de60d14016811120c60a2c1118c228e13351c63681db023e1d2c11e865304c2074c6e481e9071e05744c487088ca7065c636838f1a8e08f43a386f3068a047c0ed815d0e9613dc920861f1b9200b408890630516387432b865305aa1c440c885211daa328c3578c148e8f076c636838f1a8e08f40ae8a011b9226243a38cd90222418c145860104160b540c8817d046a166c07a90a88e8f05746a38c6d03b6047c3a3838f140237244c4823d03d21c264d49063051608341118709184740d432b8c530f871abc76a4709871e065c8a790a10689047e636838f032e351c11e815d0f861bcc1a2902f023e40b413086190c3e079c6e4802d0222418c1458ae521d5047e0ae8197071e08f43798345022a3724016902f02220a2c106811f0c46186430f82210b0619cc32c865705aa06440c682350dce17ac3848f190976328c61684cf1845328e8228ca2823f08f41c7828b032e1bcc1a28cd903ce0894111811f2052038c01282b90cae1ba208fd253023e05340ca47c39a8e31b40ed815d1b9226243e18d4718da08f413081e703d2074c816838f032e26a4831828b1c3a2b9615b91ca9353044463647c383b61f0a4c4c96f1352282c4c4835306e63dc418992588f872804502874918da0e3c6a3823d0f860444831828b05aa18fc0c88ae519b208d42f3862495cb07a4112914120691f0e6368d47047a037c06b87be856f1bdc15b83448f7f0e3c16a81110516082c8d7402d8afe00b415c42cd804a005c07141db98da351c0de91b706be1e0c1c1815d24621d0c618823d06a6076c16684df0efe32a48cb8c4c89bf40144338e76859b0d4c5688af315ca0de415383150d460ef43bf88670f8a1c6c17d863103fe41020edc3530de608f481e8623205240b466c865d0182037c06b81db059a400c105820d09be281c8cb898889bf074c07b802f068a0adc81a91bc859b0d4c5688af306f20a9c18a86a3059a1efc3e188670ebe137a8dbc35f07064a640ae91b7186a472456351b787060d7c94c9231257246dc86c8af4a36f0d4c1af8383236e40da95ccad12392315a918d23115e1490666c870f20b207a43299240a53b123c23347198c621c62636cc6d199146761a4928498db300c636919d01e62c143508cc4a33b4a74578517b81561032636cd9d1a8e467494e8c0322f64ae414d835315ba35543c68781077a440463692b318e94ae68bd83670e7a13dc05192b919470d4c8808ca2a33b33246ce929d1a8e467460152bf823224728cec11503920d7c1a9917b198e467495cc77f200a4ae2382c6090cba1c128cec725202a03048ce92b99aaa2bc2959c6812051143e88090390a1d4abe0c18f78a54b0d6c95252a983ce027c11a52a590d621c4698cecf1a614a7e0e981d504594a760de8da118fd028e29080a2a5331cf41cf42cf82be0b3a94ac04701c54a161b9927f86320e6293dc7df10ce48b28cbc6a3232d49de1898317186549ce18c8c54a4b74014433891d256a03b492d526f81560652934c24f0fa5366638982f69a8f36646a35265892a1b22389c5230e25498692d8720a4bb1a04373525b8c620a52927c1830505465e1bc8315054e14c44c88b05221621b407682370f9249e41454d9996c236649279197037a1ccc5788cc924622bc4928d0d918a5493e8cb8d9906c21e0a389c61d0cfe1c3223ec5230e261c4430b861d08f949361c0839ea48f) (q (ReplayFast.packedGroup 6 0x3db2519c22914651fc637093651f5a4d7c36f8fb51f4a165482986cb085a0ed43f787f1107621449b386150aba19bc15d8b1b1eda08a49114b1b8dc21b7c8298fa526be4d9c58d536b9e9e4da62638fa6a6cf091c12985db1ed94d9671485c7081217c49af86e10dbe414c7d282291eda2c6c123825304a23ec477d844b0272039a9b1cfc307ba3f4a9a6c66f0aae01b29a4c253010d3cd61658f349c53179c2f28b4d0dc21b7c2d0859f26924d347148ebf07d63eea9a6d3630dbe16849a482e10dc20fdc250934ca6c74d242f385a1200e2d72829d0531f694d262f3934916554d863c09132a6bf1b849b053498bca179c9a48b4c9d2b3a549505349a6921b842cf935f058e4d869b18fa4a6bf167c2d09346a693179c9a48b450dbe1b842f2859b26c24d7c34f936506262cdc35b8b6d0a5a404481992a0a6cb1b8436f8fb4a6c70f747d35361a36e1c3428e8b4d16ba13645b0535f8bce2daa9aec51909653e4e7ca83dd1f254d6e293853ea6b313e427584b2a6af2ef43098ca4a6ab1464259935389e2152a9a8d35114fa11cc542535188f211dc64a534f8596064c79b534d83263b4a40dc52910354d2e7ba8fe5058e3eb29a4c5e50bce071c5a684d316c14d1e7bf83dd1ee54d1639f8710a68744cc9a0d16f03554cfe156923490870ac4421533d8d064c6a6ccc72f236e1fdc30b8d98a32f1cbc8cb4d478e7a351a99dc3910e4d4ce6320853708c9107630b841ca66f18743458714a4ff0dfc91651d9869249fa8aac3530341211e03d8846a0cb14548aa4f1182da3c421f2c38f20c907de03281f680d701ac1f24ba7806e2e9a570c34d15c141161b39044a20b1b748824d19848a346206cc04101b13d6608491d88c7f18fc7ac51d3867e0004304832d04cd1eae8e987aaa58f14c4963510b86f2442a53dc50914f5458e1a69162856f066415b49bb86de26ea99ac37306de0db45f2533385ba492c16d533186b21c02997c35703452e963c0930c95c30d5c5d24acd959a24445705163a2c6068a996d039087140064a6872506724002995c27b12392fbe5ed90d917dd37e60798df88be74b9c2f94ea3823a04640908ea2a653206429f523189e248c2834d0690a7d4c9e2668c7aa64b14ac3bf8781200a2064991c1ad024214fa6bbc1d91aed35362278d4c9aef0ce41588d76a643134c2668b4aa63f13e427584b6a63b0d5c0d0531b86ca1c5240dc81b0a7d4c6629492a0a55f0e2c957531786620c9c16e530b83a64c2a6edc36304c6376c133531586e62f52989c4f509fe11925adc5090a0e2d6a988d0d91541356e19c82ad1ab52e961ad8ba4a12b038c0f890951775476e24b91daa5e70ac49794d17832e345a522c35714894c3e3b1891ca61b0d340d1530b83ae098a984c60900014c1e1298f748eab41f41e687550b520b82982c59d0b420b72883d10705fd4c0e63980cb14e90b4e1b182d2a6030abc0c552ff91e20a7447d4cc389aa1334661525989ce496297ec34d25ed4b9e0e992e680b707ac02d52fb87a200642c151cf89a613548e740db81b600ba97cc2ad071a0c228edc2af23b512ae2d384aaa5eb41b414752f38cfa43fa978c0150026044a977cc7115b22e8a973c1d504554b963c08ad8800f4bd400352e38b4a0f326a6c5a51a994b861c686bb089141a683481aaa5bf0bbc2314dbd86e236f2961cd3f0e59479e37a82ad23cd4ae60d88194a53b05a40b18daaa4f30ce419582e28eef07cc2ce8776a4ef058c0b48df480f301e403d9112a4e714247374d73a05e35cc1a2525989d61192929c07900e60652922c76d069e40921ffc52b06e20ffa3d0c1230f41290626a8a40a483135491fc4cd18f148c627c846ea43715fc2ba86c49cef219c802823d071239da85dc0a50bc242ea900d10123bb45bc6844d858cea36128e5c41b01ba120c84751c988d6140c24a9034a37b148429b90a70e1a416427083270c821caa8dbc5212489465e2dd8537232e185c85351af86e60dc457b519788fa36641938728a24f148427087109c03085c322828e96af0d6c3c0885d0e4a38040608b56a2130824081828aa1830a9c62a4185830a085418750bb842208ca854c387073d42862d58694808700e402140bd817a0c023cbc0890f2e4302411c8611046160a181c2092362205200fc48f08d1000e00f8002829b0c0c0a6401f804a007c0894655a04219542814823904600a408950458c3e19fc3875037845a08ac05585ec829b053481b503b83d6027c11550378cae0ae280ac2a705fb0ddc17e4edf8a4212ca76ac17f247d3a4e34492349b4305ec8844d5586fa35526cec389243536461b0838125310b3e15382ce9a8f0d840514ca9899206aa651c34f0e0531b62168c9485f309bc17c4c5584720d443d74c4d8822123a4d4c38904120dfc298891b1d260c2a27bccc724022f1205dc36709ed00b60168115017607223f1c2a706da41343f182fa8177351c05d8d7b13511f0e0f387c2985b0d9c339871098470d9c1a24ae5a24e40524d4cda1135129362d38624935300b463f42cf86a60b3c8804861804e008408947c5871a14dc594863b0e591bfe30c861f1a7d027635b872c805b02ec43082551a8e02ec43089a916c205746188bb3070e0d7c3df823d0dea0d4c016809d1996315c6558af5054e0c541de83770efe1f147c186470d3e) (ReplayFast.packedGroup 6 0x1bc2db82ed00da131c70342ed8dee1bd41768dad1b3601c436491430b96369a176c4c51b3501be111819104fa431c6c982ed1bce01bc87942a99bd601c4720427d9056088c114827d1c1637bc7228f890452088c415827d1bde39141db82291cfa088c6f786f90dea09b413b82a91ce9123e37c86f703a60ea42d6858284fb0d0419b848f0aa20bb413e826d051615746f38de30b162e3c22f8dea8abb0edc8d98e2284fb09f47038ddf1c06162c5c78e0908be436c6a542ed8b6a16dc6f3427d8df21bd413e82a98b96192213ec2ed055209f471c42a98da20bc4154858b050a388a176cde71bc637ec36882ec8aa31be437b81d3075216b42c185cb1e5e15422abce49026639022a8ce1b0d9e1772247c48f1c0e393436d9096891f123c7978e12891f425c7bb86db1bbd122e7228e2b07c233fa231c58b0b1238d2226d2550916497a220c5c316224034043443b86c24d121cbc0770096088c05642ff9532184c54242ed8b160f7c89042e98b8a173411742a98b6e1762102c6f51f19080e2958a7a83fb0e2496141e19e7e17d20efc3650a3a4ab20d8c78110ba04d642f9010825f0c5c82640638836420a01ec2530f2d00263708fb5001200f403182271f25018e370800911ee23ec762403d8d961b8436f844d1f6a002401e8fcb1f7623dc1149347058e06440f082ef1ea100f636586e10dbe11347da80090b8e0fdc1ee87f11d8a3f74114859509424d1c02282c7247a1e543cd87e7107e2144337855d0aae192c5888f2108be3f6c13b863904061c5c8944031858e00c2004cfb50dc2002401e806307c63cdc1138f9480c73e5c1138f36807b00247da83d9089a38a436f86e11e6e013411483d3007a4d2c7f2849d0d9600c40c88f54807b00243708f371c523ed4114844d0dbe1b2c1f183d91efe3f741638597007a1e543f38f37009a0f4c24e879b10a219bc2ab806d03223d4a01ec1df242e094c7808f191fb100c6177831b0f9600c43f3881c80631f343e5884d0fce4d32006c2ef12c500269248fb5089a38a436f86e10d9600240188229026600347878f011dde3c2c77a82c70b2e094c0ef87950fce12f40c88ee4801b38a41ec8031009a0f4c24e8a77084a04cc7da82290d961b8436f844d001200347d08f651f360b1c2cb812e801b00c47da82290dc2003401e8062801b38a41ec8031009a0f4c53b84251f6a1b2c37086df089a002409a800d1fba131c0c88f5c801b127436582c7247a1e6c3e788510efa1e643b987950fce00340c88a32801b0c740388abd0536003209acfb504521b84031cf7f098e06447a640318d961b8436f8e29089a3ed40049249026a0bfc03182a9006600c43d48311227500c609a86e124920aa436586df1c5211347da8009006200cc17f80631da60f641e9925500ae3bec1cb82c70b2e48f43cd879d10a20c440418115022e06c413682050aae3ba20d8c3eb14663c840d892f0806304d43709249055200cc36586df1c5211347da800905fe00c421280631da612741e4812301061d9c3b587710ef641ec42687cf247a3bec00682bb03fa091c74583eb0f42117c790400d801a08142a685570cdd003618d82ed05d209bc006439787d63ce2006c551063a1bbc1a7829701a2003428b87d302c21dfc0d042a987d63c02018ced307520f642e3909b07a241f424e803100ae3bec231923d16364c7c2cb82e70f2a1e6c3ce87e710a20c4433785570c960aa497d42ff87d63e52154c03100c60814041826d022a123c29986c90c7603ac978846e826b1b8436f8ed30d9638a42268fb50012171c7628eb11a2234541ec86cb04564b9c53c925520fa110421d84c71d5606347549193059213c424a865503c20b9c85386c8800704d40d8800283c342d48b04009a4920f6411390991df63b4c004805707a60f440a5849d084a078401b923d0f321e743b9831107d600dc780812304a24ba20f0c2c70b2e3a94768812f83c209443cc879b1076214406cc66f0aba1852004cb1b00123aa4752803b01b2118c3cd812f2429002601b8009247904be1b6879b10a21df43ca859703fe1a7c0048d131d523a941cb84a5025e0944337800d02820aa42ae8eab05fe44443e3826d0ea21eba004c79d06221e6c3be8ba71e723c04097812300123082769ced307d63f727dac3d91e7f38a42e385f08f433e5478087a11fb53cde79b83eb07fa3f4a79bcecb07c63b1277dceaf07d63dfa3f8c7f11fa60fbc7dd4b1b858a0b1c79f4a339fba3e5496f8f5291f70fdc7dd48f787ba0fac75f47f187c64d8a3aec8f911f60c4c47b444d9c52171c22683d90be211343ae86e10fe23adc1f58fa68fe308a41138fa71eda3e441f180710b863eb409992491f623bec0f087950fce2c448a18f1f08be3eca226c6e1089a3adc3f881911e9d1fd617387e722c11fc63709368889b1b849b586e11f4e1b84032844d0fe23e42226c75d0dbe1b847da8e2920da17ac1128f6d0b2e00dc2268efb2492014c78c8fad07a23ec4094825314fa03745d547f18dc248bc03287f08ebb1b7c3708fb51f4a4d7c3ae8eb710d21fd43b78fa700ca131c7a787f1831a466c79b475da6be1b7c3708fb51f4a165482993651f5a1d7477d842f076a1fbc4058127244d1d76370935f0dbe3e9402387f11f623ed45198f6d008a44c43fa875d0b2a078c7da8a33269e))) (q (ReplayFast.packedGroup 6 0x2c922c2c4cb1b3d153618590c2875f13140e685a100061be437b81d3075e177c1efc9070b050ee62638d94875f0ebc71c85c70ca90ebe2d080031f0e13ec27685a1042612cc0018e9d050b12845ae421380061bdc379926722ee1a4a0e6c00300de2d32091c28d01cb09dc58e406f80de0f6407292550445039609180e5000601540b6922282df05bc67b83fd1c81048e07283d90006048c2fa416f87d60f8c67d412380de000c0918eed0445048e27684fb10ad0396072806f023b33fc1f58e4481cb01bc068c401015b0fa467b40758ed633dc1ef8cf280df01bc03984f500461be427f86f703a602b403a8e450b4203942c1407580de01d46cd80771bce000c19b833d0b2a0bbc1848b36815b0fa4037807309ea01d403b800309fe02b406880e58b8a11ba068c33706820a2c6ab8def04ea367c6f78337067a05bc70540ad80de008c37c86f703a6123c2c185a107ba38aa037c00300960f64056813d07b2000c27684fb007e3bb492a87f30bea01b472083e91cbd01b61fd83e31c8900fe01f83ef07ba390201fce2307c6389a007c84b109e20843b9800f01a100e61788b38806b20a41334003800600d4037822500da33dc2008e44800700d40378225007e381c7228039000616ac2e98e50800700e4001806f044a00d472281cd1c8200fc07287fb1c99039637c86f721d622a4030c487138900e601a806f007e08947228e07000601b437b86f30072039466e811d0bba20b4419905706220a14030849d1b361a6c0c68e51094e35e208ec6f70de61b2c36b90a11ca1039601a803f024634b4028811d1aa2045488e4039806a00fc03781231a5a014408e8d51022a000c1128e450b16381c01c85ab03d2394407286d7084a411c2ee406180c21dc2001c003006a388a001c1cd007e00d40378225067a13ec247820d0422084c2e78e071c8a390472a86d10bba20cc188808b24ae04746968d51088a06dc05c800302a6421a0e6c03f006a01bc1128e071c8a04a40e68e23091e173c72a86d10a99073603783af0b5600d42c28e49044a391401f81290df21bcc0e68425085e18b412f8d2c839b162c01c81cd077116160378225006a11c403684ff09da18242c28451081e31b47114585807e01bc01a8129044a391424785af0b090ebe1d7803f006a1b3c7038e510252416c8b946cf806a01bc1128e44875f00d403782251c8a01bc112803f0b5e123c03681d3075e11c437c86f702521b3c2d38583081e2712367ce0f0ba63a1a1d7c3af1c0638ac71a81290ba71b5c2a6d05b0bb90ebe2a68039085a0ee43f7880b025211ea01fc03500da33da01ac06f00da00d401f8cf3091e173c044c4c51a1d00fe037806d006a022411284ed09f60ebc208803f0b56342c25984a1192d00fe036803500de089467f8cef0db60ebc208858b01121774416905707461be437b86f503a600fc68189c5193a26fc87585831a0e08442e785fb188e174c687403f8df21bcc8e3862504be109466d803f161d0226037822500da00d41f48cfe806b0fac0378225006a022424783d78b9e131473e408980ca00d403782251c5600e4044876720ae0f5c43484c51cf239f436e8e7e87af01943b290c70b12463c73e403587da00d41eb8f2e806b01bc01a848f0b9e0fb42da80651c361b3c8a4403583ee1e5c71a83ed0b6a019487987ff0ffa1dbc419808924ae466401a8d291c5e35d416c82208f331bdc37a85cf060e1b223cbc3ed0b6a01940fb87f91c05162637b86f510b10ed630583b487f31b5471a42858b160fe48b44233862220cc2ee86cb0d8501be036823300de1e6419b833d050a17842e385e30b8a0c2c2c4832f066e1bd43cb839f0f421e7462586a11d411e7637a83170f3a31aa3d0c6f5189232843cec6af1d411e5e379877b8dea1d0c3a8c1c70e89162619e833706160fac3a88e54850b074c2d0806f0f3201b437c86f7091e160c1428e230072088c37b86f50b121afc3708e5a8b13379c72a91750f520c445d44285866e1bd419e828507c21dec18587970b1217ac4e686af12fd162637a85890d5e1b4c5104589867a0cdc18586f50b111e5e6fd87971eee3a5a3bdc28507c213b427d86550dc21b7c2f584b3137a128474f46558dee1bd435f42858dee1bd42628e390d7e1b8471e406f8ef61e640368cff050a123c0378cf2850b33a41a083370dea0cf42f085c70b8a0c2c687828d0caa341a037c06f1a1e1bdc37a86bf0dc23452037ccf719d20bc4037828487af0fb403283d68f33381c3cc8e03091e1dec70585c7098a386a3ccc06d046601b46778e0707c2377c3ce85c50f311e766ef87970f333ddc70947978df21bd4324826d076d1dee03692ea8ee30fe489a476b87da0fe4711475186820cdc14686f51bce393432ac2f104ee2f843508be48c73132c70345b79c7a0f8468a4589933a1a844c943f38d5e386c6fd82ef1b59088e0378cf307d6388a037c3dd07ee33da036c22300da01bc0c88589067a0cdc18483410dee1bd436485cb051a16541f48de71b36393417783f28b2b0fa47034589832201bc03683e91b36132472a455d9c3e1b4475045518d9e1b6c70d44bd9796302c14b8c8684fb0fa41fa8e2280df06441148d9f098e3912036c229044601b413e87e71c1637bc03782ed8322367a037c4bd1c8901b613e87e704460cdc19e81910612) (q (ReplayFast.packedGroup 6 0xeec4e283a910321e0442e872510aa03043048d38885f0c6c21788190f022174392843310a910be003851726b50eee003851726b60c6c1d48819077610bc4e9431b800e2714109831b090e11fc25389df0a2e22a48a980cb0f0a1e044028819086a138c29f440781963e6218dc31b000e27141d48fc31f6e102c37084c51f810c6e00382130a2e0c6c20387250f02118e40c935a880f284c06080070752101c109831b138a145c1d5849f08c6032c2c3901110c61f7429f8525081a1e8c2334587800e0ea420386d91f45127e1d486fb0ada0eac2bf90b10d263efc33189f0880f27142038487093d101e00382130636271428b87250f0a1e0440288190a7e138c21a847f080d127e45480cb138a11fc231c00704260c6c203c4d513c1084e20385490a8a084a203c3a91f86389c71284a2863727141d4831b0807121c203431b940e145c37d856d0afe0ea4450849f02ba143c407869513d2218c25c875f2279001e00389c483f70dcc1cc400788e20ea4231840d014e001c18d851b093e143c0fd89e8800f1bec2bd856d003600a431280e313be100c2538533000d129e2bd85750ada15fc6bf449f914205744b74007875211c400384a708623f24717849e894f0ea477f8d29093d128e2a1849f8a8e4082231c4710752103423181fb091f13344f8446393be11dc05388a888b713544fa444d815617ba21dc35b0f0221743548724885f1e0442e8d2f2265101e053840c880710bc216855487f340e442a43bb8f02217489984a720210ebe1d483ad0a320ebc8a584b4875f0ea41d6935c86370eac1d492d308a60bc630482ed81821552154c4a1094637b2109c3a91c7638f42a0902083f70eac1d483ad0a3e12cc8c184530cba18240608d44807b164c01e41178c02181414840838ace15c43144081822e020a037c68f267d00e625a9275096d00d602283ba8017147421d400380de002c2478039000600d40408e5f03f6173c18d8e4083f737ac72082a9098a214c73685cb1ccd020600183af001500d601c80030016123c70486d30db639b42e38e5e8007000c00585ad156a0d041978035001607ec178800324ce123c037840508060204005840305e21b2c17686f30dea1d0c10942f185e20bb4001800b1dda07ec01c85ad00b2421419786f30dea0cf434483bf16c62dc45b78b5b0a5214fc4a6881885e3002c2d68003156a0d04197803594f200d2176c00300163bb40fd844d0d122da4001806f001607ec933848120fa100c202848f0102152410940818dea35c47058cef1c0e15442e78ddf0102116a119ce1f04271b6c73f41fb801607ec02c85ad210907ee001800b1dda0cbc19e92348073002c247803908e2172c98941cd86b6409442a4039839a15440fd800300163bb42e8908d007201bc5a783bf0426222c72441fb88e2002c2d683a90df21bdc17684712626002c24785cb039a174400182f1046607ec93383f907bf1ba45b442f180062d72119c03900060cdc19e849f094a0c2c37986f5166e2db45b5891120661bf20fdc1fb1af107360e6800b05e2101c7228471091e16b41d4806f0df21bdc11982ed1bdd0bc6005848f00063bb40378337067a49541ef8e451c0e171c2e48e550616379c1788c4687bf05b4197833d05be1a242fa823307ae37ba119c4c51eee39f42e58e7481031d943fa8232807311c4005848f0b5e01bc27f84f501020f7c01c8cff0b0e33dc23285cd23f233a201cc00300162ad43048341065e099c23880390016123c0018eed00b20ea427f84f5067a13ec0e984670c8a01cc09580b90226421c94e8e3302a50f7e0058471075f0ebc247428588ee32b2040c081039b11c4005848f039a171401c41cd8826073201cc4712625002e142800b1c8a002c0018337067a381c23183df0b8e17242ef8e551bce0c2c369803887bf168400186f90dee074c1ef44638b4201bc00186f90dee074c23188ff0b05118e7038337067a171c2e48e550a9a379a142c00b1c46002c037800309da13ec70386db0bba20b482b880d1af2499c72884b305090fe636a86db1c2d0ed60c98d78875f1714989431b898a39b2176d0eb2625084e37c86f3149907ee2628d88801701bc00182ed0b6a002c93382130d9607ec85b91a91056431c2638d65098a362483690f51ad907ee0fd84c71b2d07ee00585ab0006499c0e9806f075e35d40c8841119e601948cd87650ba6131471c400b85da16d41d7806f00061bdc27686f30dea13ec0e984b308c6002c1fc8e350bb220ac41887cf098e365c0fd84a51aea063c208858b098a0aec71c8e030ba60c6c2b3912883f738d427d84ed096601bc001832f067a2d2c208818f1aea1b5c701400b85da07dc00584a10946342c6c3818f098e36a2005c2ed08c613ec27684b30b6a0ebc0378003065e1bcc19e8b4b12062d7c208804b0016063c16f81fb164e169c1da8e171fee361a1dac5b50746209c36a8661105a20ac8d4882120ae0ed46c0400b8b6a131c6ca86db00162e1a176c3af00de000c27684fb1c560bb42598e7909422d2c208876b031e1b423b5ce0b1cf20cbc19e8d7d0daf0b7c1648b2685db0ebc715806f0006499c8bb8d7d09462d2c1768410842716ac10946d1898e367a176c4c705d91b3e0c98d7c8c5b1bcc37a87428ba7431c37c86f711fe160c2e790f51bc5162e5a88b4b0cd6) (ReplayFast.packedGroup 6 0x396c8b087a906222e9a2bfc6f70dea43822bdc1911b5e131c72d454d866e0cf434f854c8aeb0dc41a6850b264a068a2b6c00704ce098c05c9074891f01241314079800e0e2411e82ad203237c40cd91d3177600bc03c922887770ce419582da81b7001c06a80da8643001c2d38e1c8093001c07b8084807f001c97089d680370c841cc4007807e2714024800700360eec0e44007800e286424781970de614847c2448f837e123c502448b869a04ba0fdc34d03f5006e0e1801a84f31cf405d401b809228143fc801b14250186153910680470e04919401b80361a7c01186a1143d008e03083872309006e365801b0aea008c33181bd0da241ac1c087c10916256c0248a050a160124502880d0aea15ec2bf856d1046018423484710a7e1afc40b88670b5a018479382790e3a287a368c0610036443c0768383037a1b2c1af839f0da2122c2ba857f0d7d1b467c188e3160a287a331c1bd00c2006c21a895b0092281447185ad0a1614ac1bd81ad200a205c0248a0511c614ac582853f0fe6287a2edcff504ee3e7a2d5c35f0f05117629486d4889b1ccc85543a98e7a1fa212cc5092661006e1d481c3009228141c3801b08e209621d4c1c3003611c40248a05037a0ea41cf836108990ea600d8471009228141d4844d8f9a14ac285800725921fc21d4c01b08e20124502873304b3142c4548a1f0a5214fc40c8781259a24c2014c4df20e1006e0e180610752006c4968f6680371b441d4840b0af615b431485ab089a006c22e86631fa21b84445401b8b5611341d4840d0bb63dd42bd856d0c521cf400d83a900523f8c074876d04b23c1a331c57b0ada18a422e8fe28b57070c02487fb140915160018dbb0942375212cc259124514160019306875b0d041d644a384a63bba245c7330a8911762d58a1888b703b4060813e875b000c131431b82aa03040cf408d86ca4aaa03ac07509150186318857b0aea00fc0248a05094611c404680610c92117418d86f3075a121c4e6899f0a164c521d6c049140a07240cb8dc9204214144d883ad06e60db44ce43ad97aa287a18dca050cc611fc3fe4061809228143fc8061011a1d34251803f0636117c24383ac86370c6c4e443ad940a1fe40e492af24361fda030c049140a1fe4046806103921f1c29084cd08b50186251803f00c10eae1ab82570345023604684a3007e001c1d5847f13910eae0248a050a160234251803f0de6148c1d587330f8e117422f864708fe120c81089471122233c0798d608757148c37984a308e20124502803f0c62117423f9021139a065c5ea837f119d023625184710092281401f86310a160eac04687fd103a14fc40b881910ce1e041d681a102aa1dc44de89d3090e1ffa1d6c31f06a61c7c4bd83ad13f92076024852714091ffe0d083bd02aa1dc444e47fd800e142c238881d139227942948bd5090e14fc18f88b31a462062046c5450e660e1c1d5856d0f82023495b852113e10eae2a283ab0a870e1c3ff43ab8092281428584a308e218c42bd85750046006c014864908ba117c41086f3037a1b443fe848711de22e4071852b0a7e205c40c87810a864b341d58587047a0214811926a9043128c318881d037a1ff60248a0508e21b4424387fc903b001c512480d8a5214ac477480b80060d04197826287570eac49e92c7117d1ffe1b0915a8947128c01f89c5089b0ea422644a3800e01242518a048ffb142c2948bd50a7e0c7c1bf881910ea348c46947fb915211dc4ef444d889a10322d6c5ad115111362ba856d0752113420547f9800e128e50c84a3091d1fce23887f28feb1cbc71847f38a6e008c1d58029219611923f8c8b3259a24e23e3c1970f8d1fbe8028d088f9f43ec18447cd800e23aa3e5c38b19d51f1e37a9164875b05b41d647ad855a1e5a3d1d01325ed1dce1b987728f430d74944479d8a461d3a3cbc68306ca0b7a25dc2ad071a46221d6c3a9075a1a3c29084ba8ee70d2493d928485fb0a9c18a86a505f91dc61d483ad0a4212d23b7c7ad03411db67e184331e0d1dae0f282e08ecb0d7485446fd8e921b9a36ac4770a7d17b60b98ff885131a2467c41af8d3e4c62024c6d1090a14cc024854b0a3a1512024c6d1090a0ea420686d50aea15b4024873b089901263688485009214cc1d584670aea15ec2f686490512044431880ed0752103436a856d089a1b840c8830f000e23ac51281af13311b5e28e85350e62152a2f6c6d50aea15b41d487350bda45ec2f746d587521b44242840a8da300fc4e24663800e27222eed0330ed9174e34d86ec8b5b238c079895a8b57277c30989308b270a9c82145878706433a21ac383208100fe26984d7007e10d450384a3000e282a220c2530881151e36e80ea850f0e341434545800e28622a1c97b02be4552271c3eb08020fdc7dc44a787ba0fa475e44a38d020ea41d68ede893f040c181443589a6133c4f442138a560ddc83440498a66353a003c007063600fe10983a9007e10d4024854907ba395a01fc213075200fc2a483dd1cb510d61d583a9075a128c3f885450a82140a109c3ab07520eb410984710fe2151c2a1803f0092140a217c3ef07ba3b021fcc3f92265100e156836325210c6e18d84a6875f4cb456c431b89a6001a154c1cf03a21eba003c31b055227c41d78007094d0eee1d48402800f001c28b935b085e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7401b803d00ee01b42e880891c1e392474382c7184e1ba426387991b45022601b858d007a01dc03680890086048c89088330622131c04d818d1b29026e1638ba71b52063c685408980060cf419782dd00da094c1d68b7c806b01b401e8037029202b42c68077006a380c7119121105a20cc83d83112172131c5d38d751b2e063c679403580ee00d470385b503ee46a46778d71031e0ee203bc6f70dea1b2c42c8550806b163437b86f50db6051c03b808903ee394405780450b1a1bdc379905720f600d404381e3093a0aec34d85a304a63922044c58d0de633dc685859922420aec4169057006a127431786dd011101de03b809a815f20b46b78e550dba216204dd1ff076901de8ff81470db6163437b84ed0de613ec2cc9121057620b482b8035093a064c6c3809b0d36168c03b40ad800613fc27a84ed09f636ec8e085b5000636dc36d81f7235233940c98d6880ef36046c485b30ab901b601b827d006e00f4036865d00060cf419782dd08020fa41fd8dbf00ee33dc72081331c92000c6df857b04a62e12036c595080202b41f483fb015e01b42ab827c815f0fa400386f90dee09f47288e4d0b5243aa036c6db07d2000c2d8827d1ca236fc9258d790baa41fc85c403d806e00f406880370ba2000c01e8231169900f601b85d10292000c11680af169a0cdc19e81910612000c2e8822d00da047419e804d066e0c2437b84ed0dea13ec3648567007901b62e8855107be01342bd85d100061be419786f3067a492c8f682db0b5a16540728307088a01b2072c6f516122c6458386af00c902be19b833d029200dc0c883090006174411680af023a09f4072411d8dea1b7436140e58dea2d4c19b833d06120fcc59840af866e0cf401b81910612000c2e8822d065e13b437984fb05ba12cc0578b310b16385c6fb82ef1b5102be13e803681371b74317911b096901de1f480439ca20b1c703403da37e0f4a01bc037007a010a03ace03058e38d2021c6f30dee052402180af00061be41a0832f02c201d4072859f0b36098c27d84ed0966000c379809b00ee04746ea8dbb07ee162a03bc4fb09da12cc3798e1700ee162a08ec11d04a638bc74383f7028d04765868b07058e0fdc71a409b800633bc67285910136342a072c6f70df201d407285770be1039600386f70df201d437985830b9203942bd811d0af61bdc37c8075039605bc92483071625072e37b86f900ea2d32072c341239a1bcc37b8043015e000c37c84ff065e13d411180e50c4a189c8d3826081cb0d0419b828d00060cbc1318b0d01ca08ca03ac00725ce01d20b0c6f30ef6052203bce0307ee33ba021c00700061be437b832f067a0b7498286e30086160c2e4822b0be9010e2bb85f2807b00dc0a480030dee0cbc19b86f3067a06440c982db00ee011c09b8f6f0612010c01e8123015f1b8c716403d807a365431c8e1a807b02bc6cd8d931b5a01c401e40af8992131c72a407780060cf419782db02921be41a084ff09da1bcc37a84fb04c204741838077015e29dc25a81610b3a048c5be8b81076238d42528d748247000c0918db71baa0b246b441618de61bdc001833d065e0b6c27d84ed096a1a6c5de8545170a048e86682c7059635c208ec59b0c4d02be27684fb09fe0d04197800304c20cf416d81490de61bd4183807714ee2ee45bf84b50a1e2ec203bc45908ae167c02683d30a9244ac25b40758bc24562032c0031bb20b146c440438dc215fa01ec6d322cd00de0a48003065e0cf47058037007a4a7c11680770086019416d80070006371c6be804106820cbc19e84fb0322029404f8d9f02a6050401780751a6609841288b4916fa291c3cd81270efa397c0b0854909b22e0a03ac0af1afa000c6e381cb0172355c03391511c5615ec78c85ad1ce211141298e5f0242291a032c193006d010e01b80031b8e0194705403d806e000c6e38e0b007a38ac03a804300ca2c92021c043006d00f60018e0b065e0cf408e9333007904760018dc7058e0b1473c924b1af901d61ee8e4480cb0b14367404380060cbc19e90b2806f000c6e38e0b065e0cf411a803705ba39e41638b2500ea00f60018dc70af62c1c12982510b6d00de0018dc719fe08d47058e45023a019447e812307ae38ac0218d7d006e39f40c68584806f001c0018dc7006e1be437b85cf0b06168c01e8e708247382c1a083371bde153473e86dd0caa172c0918e7487af001c0ea86f90dee16a41eb85828b6f34cc78c8e708a0b145c8b1406d80da14122d6c4ed09f645c22c8c00319ca094c68145058a0a398a183c0030b220c1c6e5459184a6094469b457b80060d0419782611e320eb22aec591008a094c976430784ae3482072cb0d060e094c0728df2860f13ec27684b3000636cc2a2827717e108ce0018dcf04a63a0a0a4c55d1cfe0c1c119857b1a2a000c6ee81491cb515762ae8ea1098a396a2aec007060e387c0018ddd0df21bdc197833d0b8e15fc71486df0012160c74f82dd058e2592119ce1f0d9608cc2bf86d31d410c1e72d80070b5a07542bd8e1f0006377437c83410dee0cbc19e83071cfe17242c1859d0b3e166c9828e9f0b6e3a4413182c704a62df2183c5ad000637742bd8d150dee0cdc37a833d060e0c340a486cb10b10c1e0018ddd0af634542d683070aba05222d6c2e7000637742bd8d151bfe) (ReplayFast.packedGroup 6 0x14748db868109721bb425b814b26a507064768ff9141906de3a5905882670c4c80a40f78292424a07ac313059d017604f81e70455014617f8a4e806f09b41ca824700a2474c01b83831be208f41ae833b177604cc1cf805d05be0b6c0f2846101ee44b40e98079220a06dc8cf86470676065c1ae80f515622cf468486a50f1a2dc44a6873d16e503d6882819701ea1abc55141b78002343473d8e5307da16d48cc90df054103d631891230e1205cc3d98b3b0cf60bba028c037070608f41ae902f202e06dc0e5838306ba0e7c02e81b704be0b84383823d1ab2168c01b901700a214f40c780f51be204cc06f90bf03824064312874323e63e0a0e0c5a307060d741cf87070dc6189466e85711ab503d605c825f05c2168c383823d0c0203d4929847c831f0a44072828a80a306dc02e838306ba0e7c0c7805104be3c22028c383031e06dc01b9019202e08f47ff87b705a6014481481c30381063e0db8383006e405c1ae902f047a063c0e5cfff03e6014400341c1a20600748d6418f836e0e0c11e835d1ab200dc817805d1be2097c17085a30382035c06f844f0896186c23e8133031e44b407281cb0b8a0ba4207858703ee10bc19e41c180ba06dc12f82e10b46197430480c10706189408b812d0382071c0ae41c1838e351454a41b7806e40641c19017047a0d74811826103e206dc27d8109235906de1ae823d04c20e0c01b920b0b4e356481782ef221e01ec21a405d847a00dc1ae838300ba36c48e9834480bb00dc1c18df1047a0d741cf82bb072a013c09981c11ffe07cc0f282d105b20d1407b805d225a06dc1d691cd07b2432436586e1031a0f4c2228769063a33d467084cb1a190c7618e87d10622022c1ed84c507ce39aa1edc1291c7d0f4e8c683d31d36131472743d387a61e9471043d3898e175a1d6c383047a07047ff835d006e0b441a280f7036e037489681e505b240ac0cb804f1be204cc1d687eb08220f6c323833c875b08f40e08fff06ba0e0c01b82d1068a03dc27781b70a02114489681f3009e104c0b683d2836f0e0c11e81c11ffe0d7401b82d1068a066c84a81b702763df219ec33d1549070601b8609000240641c1823d0382159c31081b705160eb48bf81c3003910be271842f094e3ae21d6c1c10b36064c66e433d96a61c245a841c1870600dc3048001202e0d74817804f000d00de1c1835d073e0cf437986f706821be4001803505ba0b6c01b83ad04c2168c0e086931a9a1b8c312844b243907061ae833d00060b6c1c18341006e09845dd82dd075a168c0aa865d073e00d437c86f70de61bd434484b102ce04cc0328743038215243318ded11ce400c5114663807a17142054037838e0d7419e800305b60b7437c83410dee1bcc37a8383073e198c01b82910516019434387428cc70cf41ae800305ba197416d86f90de61bd41c1839f0e8644ac8f68687060e198c00186f90dee08b494f820d0079198e0aa86f31bda2c5a32ac2ad00f21bdc00183ad01a20b7200ec01d0026038a327c7b1035518e6144907d200d18be28a80cb22c517f61a6886b10de1e043c892bf03451076122841c8be7120c8d145d98c8e443a2eac0430e5117462958df88b6f14e434b4321847a418c145902d064209822d9c34d0ede07ea2d8c15526c116be2f5908c8b5b40147fc4599877e311a2cac485228916463c0885d2266406c380458d890a1b5a2c5c73106ca1c422c2c5350a3a1ca4021872a8b07190431d803c8aff171c32b803c818b171c06240a18a6e42ba04bc0a1012e00ba279c71109ce13bc394902f0239106627384f281030d9c616904520b2186401e40438b964164300804280bf1adc44b403380be00cc04040b78bfa02dc090842708f610644034011a266004439245578a62155a2bdc77f10b615763928855018218242ad455786fe4014433891d0e3e03b4318888088d7193c36e86c4884314dc210863b08d5154636291e70d7d0f9e1f38f30800f001c421454d800e36620fec00703f9151600392fa89ff001c6bb44fb800e3a12270c007253912fe003927688fb001c6b94459800e449a22bc007232d0fce00391c887bf001c8de43d7800e36121dcc0070dfd061e0038186876b001c7194379800e2ca219bc0070f890bde003847c85df001c81a42cb800e275a13ec00722d9094e00384be8467001c87c4223800e455a103c0071be908160038daa83ef001c6c541cb800e08120c7c0071ad505be0038d5e82c3001c6714149800e34fa0a3c0071ac504ce00387aa823b001c17b40f7800e03da072c0071c3903460038206815f001c35940ad800e419a04dc00725a10226003928e80ef001c938406d800e43f2032c00721d5018600384e08087001c852403d800e160a017c007005d003e007866e806f013c9214035807a000c27f84f509da13ec01a91c1000613142638dd90f32363a01ac007006e00f403b803500da075400186f90dee0cbc37a833d0b1a010c2d4924b0b060b6c2d785cf0bb220b483d8061164a30a40f182110082304c3578d8880c3001c01e86f70df2075401a80430b52160c92585cf00c2131470382c51af101860328e1a8087001c01b803d00ee00d403681d503fe174400186f90dee0cbc37a833d05ba02242d285830b9e1ba45a78ca1184e14b41088043098e3124262837900c10226001833d065e)) (q (ReplayFast.packedGroup 6 0x11c409f425986e20db4463425183aa075c1c783ec849314a438f41a5822a002c07041718cda07ea074c00b05d203864d6800d863a2292005c1d903a60034193800b05b603840068383038623d4478829910ed03860c992e68193219c3e982730e3d002e0068381131a032437d800b001a0e0c1c083870afa15dc2b785810c92038436086951436255c0ea85db0d46283a070c0c9001600341b580c501d224bc070897281d300341c1895681c30a9c1aa86ef0afa15dc2b7858104721f6c43282591afd0326006838501920e0c46088bd118608e41a88381118e22ec1b582a7070e23b437882e910e6071c46c8787259903260068383070e032449d8961121a0ba414c88b4819300340e1853107020e1c1b585770b02074c06480e10d82071c0748171034a3554455824910f5069615386f10f1a1e4462a886f126a3ebc49440e18a62070c064800d070203a40708171922e0a6444340e992260a6444140e183861bc4006836b054e03843c68d55115e21ec6a3831511310386006838106d603a462a8d47060d03260068383004e1bc41c0836b003200ac0e9890f12be24fc4a1887f06a20a9c0d28d47129e05c4070887d0192057c1d641a587020e0c4a183870aee16040e986c104922572074c995126e43044ba400b801a0e0c1c08387070a0dac074800b126e288c4ba88e7132a257c11c86f106a20a9c3d7878d1aaa070c457400b801600341c18381070e0dac37782c1034a25e449d899b12c20d5411c82a70f5e1e342e881c311690696160800b0a1200341c1836b034a243c0e1887f264a33c20d2c2c1034a00341c1838503aa094495a83db038621821edc27b04ee3c72128c2c110de1e446aa83e710de1e446aa86ef001a0e0412881c3110d094643787911aaa21ac006836b054e315412842c1801a0e1446f41a587360032005c0e900160314006838307020e1c1b58929141a261c4a9896d141208e415383550de21f4c3bf8cf10386227a074c65d00161cf400c8027001a0c9c388852301d200ac6a3817107060e041c3836b060e0b044bc899b12c2279c4fc8351054e08e40d280cf02be1dfc68d87d2858300ac00c8171058224fc14c83e685830d4437882c1129e26144e7823914950b061a886f103a60f6c4a1898104720694067815f0efe0b0476b43db86a21bc40e982a7062a2524880815f019e0eb63bf92391dad0c5615383510de208e43e9877f22010c1e0068383070e0e1449d8913117a243c49291010efe40146aa8251838621ea005c5770ade07540e9800b206e23c2005c3ad0b0200341c383810aee1b045078385070e0e041c1865d0016094450d898d0a52074c4b982498d460d4418a910b04923daa128ca0d11b2261c4a9896d06a214c411c910a801b003449781c30ade1bcc2be8019004e03843138306801b075c0ec800d06c209421cec405097100364978203001a075c01081d9068a0f6c042400d873a080c00683db03a6095c25143db8032009c09b80e084a30d140e183da801b003412843ed82020a2a1f3c1c3110509461f388f304a10f9e0ea81d3045609460e18876801b0004817800d04074b9c482400d920a0f9c1ae834703a600340938f7504a2071c0de8202801b0064013811501c207540ec81d301561f3c0e38191032600340168479138100360ea81d31eea3bc477b8ee1001a3b6a1f3c019004e0454070835d068e07540ec81d308e20f9c0c881930f9e071c0de83ed1dd63bcc77c8ee3001a3b721f6c0c9040724dc494820311790f9e2be856f0c4d0036162800c87b70064010802701c202121e9c1d703b20d7c985930906890eb64b98a0f0cca285219ec62306ce4c2a19ac3d109690c7614e892e85ff07540ec912e85d3029497342d986e207540ec88830626221c29781ab02e60c24187838d0d3e264445a40c5838e031450a89ad038a22944b9829d053624141aa81d503b2074c9738191125e255c88c898d05a30c4c5ab909c859f1e0442e855c854711b40ca423186e20dcc47641cb8bd61ba2062c73b038a14740df80c512e615f42bb856f003200ac2c08231106e16544498545111a072c0b8889902be0ec479942a18032009c07080bb1a3908c64b9873b037e03140e280190056009c41b80e3039605c44ed80cb1db2057c4f641cb8afa15bc05191b706ce18a20a5c36704c103164b9873b03aa074c062814b064e028c46a88bb099e232c05590c48297071c4648313118e22ec0ec81d506160c240c881d503a608c416886df24f903164b9873b054607140e382cf0a6a017c394875d018a0a8418988871bca417c4a140c58e76017c0e3856f03aa00640e9878d0f02072c340814b248e3a640c980c4859f0a8c0e289730e7600640eb81d3004e0b3c05d836701c60982169c17324310b3e16781c703aa075c16982d90a620dfc17f891912fa0d4c06482e90efe40144339219123a355417980ed24c2251217fc31313190ba600c81cb033a05540a542d9936a0c4c4cd42d3859e071c0ea81d906120c2c0c892ff05a31cec28e857d0ade07540e982310dbe1c3441b8628859f071c0ea81d903a6222418988870f9e21da151c73b0a3a45140e2873b064e028c2c0802b0936147482c83350de615f42b7801903ae074c01385410a0610f407182a2854334244be41cb83960c4c8808984839744044d1414b8e76) (q (ReplayFast.packedGroup 6 0x4e40239102840309d4034820083c73c5c0f1419d8b46180c01e400b801606721c2c00b0709044e005811283a7002c0e940f7801603da04bc00b012d0f4e00585828087002c021408180160202006c00b001901e600580788773002c2b640db8016036a01fc00b007d001e0058006876f002c2a641fd801607f21dac00b09c10e6e00584be866f002c22c432f8016115a190c00b07e50c4600583de85ef002c1eb42ef80160ee20c3c00b030d0b2e00583b48407002c10142b580160cda14fc00b05ed08c6005823084fb002c177425380160b2a119c00b04f9081e0058252840b002c11941d5801607520fbc00b040d058600582048293002c0fb411d80160582074c00b029102be005811c815b002c057409b801602b2044c00b0135021e005808880ef002c03b40618016018201ec00b007900be005802e808312940208086801724140748247001509be7f7927e84b30e3c0da425183d2336202acab500aa12e210ac20b021e0a3a0dcc3bd196d067639e836105ed034639d91e48117019c0588756810f050421f4075892a018a032ce29223d002637380090dd9000e1c492d9065e1bdc1909063047a0a2c40580d10c1209bc1c288150006030427a8075024606340dc8555155d000e19783890dee0c84060880b0df2418c11e828b00ca16942cd80d10c121bd496c826f042a0ad43188385102a000c03a8349024605540c6830d0d3e021c2aa8b72810f0dc4298872110d61e040ce40758aaa2cb2001c6f5048e09b40018b2f165a1c2459140038006045403a813702760a7c3da87b920f60c44043825104b23dd41f8808a856b0e2419482b3056a02241904385871208f414582150de60d9c1c28089033248921c2c3670de60e2411e91d321220c82137c3630ca9088e1a4822280eb01d413743798712442219ec00317150c2e00191d485d314642ca41d983b215fa168c381211501be1b2806e8583148c99b405f8e6a017a151c61b1a7509be0018dba84b3000c67242518006371a118c5cf1acd088e18987e284370e4488b4203871a0de200cc019124d075e2cd877683ab0e3411141d386c20e1c089412d856a196a089c7330baa1132071c72f0145031614e8b14804f2d1414e8b128043401c55a8288801b1cc42c2400b925e15f42bb81d503ae07640e98027001a0d7c98582610c1200040628021001606d4324839b01c6080c096811284070f6c79482751f39038e0e1887e818b075c0ec86f5070e0d12010ca1503ae074c1af826101824c2c3048554801b009c49781d703a6038c98582651ffe0d1c1b389ad12e60304006820305360dbc06280dd0042094406081d503a61bbc392877f0f12219480882bf058e1f4c1378271025a3c52062c00d03a622bc44f82d10a2e221c8b180c5063222aa101c00d03a6257c4a982d10a2e1c944a18789018a2194407895c81c7009c49781d703a626b4118832704c2038c005821b026e080a10dc21b10fd0946174890a8463182400081d703b206d4071c0e312ae086e14d88a4836b1bcc61140e383a60a8c1b1897306162852070c0cb0aa9009e01389ad04da24bc2be856f03ae074c071835f0de6202c01a826107b21894212844f03aa074c07083b71b66086c6f140e19b7e086c7114027804e24ba015c3910689009e0708251070a009c0eb81d507120a2c0e982e912160d9c0968260804f0e540ec81d307a600ac18b802705d224241b182dd0d06242a015c259069a00ac05281b5067a08c416088e6836b15f42b781d703a606d4060826504c20d9c31241b584b20714010402b83ae074c4858367067a09840da8900804f0ba43ae402180320084015802722c6069428589d487a70ba447c438583a6038437d82a306c625cc185c2d10df60c2a070c39501c228540e983ed12e60b44185c00d0aee15bc0ea81d3120a28044c680c5206d0b461a682d085ff0e1497b42d993722472151c57d0ade075c0e982610b7e4c2a150c2a71b4106d606081a58a2a458a071c38307a5002e07181150de606941b3800b205e0f4c3d3400b822a06d41cd82a1001506d6151838f03690a8e0718e04836b26b414d89568227008401381b50225052e1a983bc81c7045407182a10295038e08a873f01c30064013814b01c20cf4071414b83ae074c005814b01c1002e0eb81d306c20984005427f869a14540d04231801a28220e0c6690cc21592062c1d503b2031435b838d06150316062850b12e600341a682310a4e4a9413f88ed03820e64767878d103224340d6853f05d2048416c41c191da149c118850b069a074c3ef87e10fca40143c0885d0fba07040d68ffb15ca14fc0b980ed02aa11c4151427f92e6031411892a50a4e1bbc1a681d503ae07640e993190e3e1a7c20787df0fc240143c0885d1d9e3fec3928ae524e6215416180c10fa6093c185830f05fe3d7c193817304c209fc7fc8ab2881f4a9498c869f069a07541cc8ecf061e1e340b98ff911bd03160ea81d90fd9003600680c4880b2d5c3c643ed86c60fb2062c9050aee15bc0ea81d3206d003650a80c507da0d8c0e2800c87db07640e983e7a29a0b721d6c16d05b50e163ef900510ce0c1a1b5c34f06321e8c407425986da0dbc12c825112850c768c38398862b0d341604307923a47dc95a42c18a56142c1cc91630fbe1f9406090050fba06b429f80ed04e7) (ReplayFast.packedGroup 6 0xe84295850b074a0e9c2728789014205542b6915502da25da002c3a10a1614ac1d283a709ca1e4c0508005069a0d4c1ad89b312ee1e846848996800b00141d283a70742142c29587d510c6182442a800f8142285a002c3a10a1614ac1d283a709ca1e240d180c1263e10f440c853f08e21f54431849d0142423c0028855142d00161d0850b0a560e941d384e50f12068c060843d103214fc050843113c600144d0813506f6252c825892119e2003a09ac3a10a1614ac21e88190a7e12fc007c1c3112900161d283a70742142c29587d510c6404421e88190a7e13943c481a3086206843b087930ac6158400285590aa6157c1b8858d0732132c007400b8016287208dc173096102861d083a301421614203872f1cb204d408d83a1014214ac28583a7074a139421e8793103214fc23e83711ff212fc0b98583032a029c052932088fb0e84295850b087a206429f813501421614203872f0afe070c2c184bf06ee1a9209ac3a101421614203872f0a56142c1d383a506460d34272857f0f26070c2c185d10b69046e1d080a10b0a101c397852b0a160e9c1d28155026a0c7c191834d09ca10f42bf87930f1220640e181ad033e14fc08d8582826b05541d0852b0a160e9c1d281a10efe04d43eb44078016161c1d0413587463962050c1350142284209ac3a10a56002c28583a7074a351c09a84e5087a1e4c3c488190a7e0fcc4db84e1069a0dc47fd84d302e612fc0aa89cb094e22da1f9c6810a420e84285872f01c646dc19383470342055425c84b70b4a13c4394872b0c0202ba09ac00b143a0e8c3978e5880170e8428586f10a52140400586cf014206f447240a189aa0e82005c0a10d9e0e84294850b074e0e9496b88190a7e1bc40de84070016175c1bf84bf0386223c26c889a80171b3c09a81bd07e6070c00543f381420e9c1d283a125ae21ac34f89910b01002e367873d01420e841d383a50d661e2496b88190dce1bac34185df00160fcc1ed88a6880f1b3c09a81bd0e7a0e841d383a50a524b5c3c6886b063e0d4c1ab871d0d3e1b9c34188c5122a24742d581c308f90fce4b4910113a104d605083a5074e0e8428585290de21f5443186b30f1227bc50b835b0269028636783a10a52142c1d383a525ae206429f84710de21f5443186b30f12351c1f981a10346055406080a120221c0c354865d0c124c7c368908f080d1b461d283a70742142c29486f107e61b3c96b88190a7e0dfc25f81c3114d028636888e906fe0282368c1bd0d9d02861d0850b0d9e14a41d383a525ae206429f86f1097e02821f9c6cf1a8e0e84285834706a60d6c4bb8689267e0fcc4cb400f85920eac00746cf8d9e23841d0850b0de214a428046cf837626bc1d085290a160e9c1d292d7103214fc3598789261a049c45346c58cba4cfa360c35d267d1afe29080610e191ace1d0850b074e0e94378852909c902860e188b080cb0e1c29b80a1040e019439446a59c62263a349c4831b8515b61d383a50ad903a629087110e1a0ca430e861701d203dc87f82528cc70d340bd852f0c9d198620d8d1e8cab187c38a4627878e0f241e9857721d915f629b857c8c4b11fc6a446038d1234022edc4730a7d175e46b84d9119917569a8853e8b9f1c8c02145bf8f1a34222dad05f12b11636295850906e24c8a2c3c4cd13f5161626a84cd13e514061d383a51fce0dfc2804583899a226a2c0c4cd11ad15fe26689a48afb1d3439443a18742280a2bbc063092e05820e9c53703a515be398905e8743071c1d089ae8adb44cc28b91e0880f06f446843a1880e270c26b83a08acb026c01783c9096915762ab857a8a9b1a3c81445018a0215162648990874328442a28a1d0de20e844ee83a7074a153439d8a17037e238428b85310fae15ea2a6c3a1106e27722a2c3a113ba150639a88368743101c4e1854508ea0e8223ec885128203cc46243f38de20e9c1d2852d1fce2442176c3bf07e6197467e93590c120bb48584407880e06fc470442f8cba1c0c3048cfc880f11f42c6842e87430e841d28ead0a2a101a217ca1d0a8211f42a6873b085e28422a0c54113b9153623e851d0b29150623e851d0b2a11f439d85410a621bc41d383a50a2a1ef443581c524fe22b22a2c1c5114d150623e851d0b2a1cfc3788531074e0e9428a87d70efe3ab44d74501874e0e942728793035513d61a792f689c348640d58371136d11f650b84e1038a14bc23e85010e6a0dc437783a7074a145c3eb87bd09961dfc3c684f51159140637783a7074a145c3eb87bd0efe1e3445391531bf220dc82f894a88fb285c29781c509c20dc437783a7074a11f445b85170fae1ef43bf878d09eb4c3408c81ac88fb285c29784e106e21bbc1d383a508fa1ef4435878d19524a82271d0050f221f7c43792f70da64a82270c1c7135d132e1a786ef074e0e943eb87df10b64bdc36c8e6e897f0e9c1d284e50f261e240d6811b034512c60aa84a7814e0652251c5350e6a152a23ec517142d11b61ae90ee88c30ab48cf80ad246511761c48209051a116619c89a888af401443382d888a30f6c227d055029510fe289845c887b0e941d387bc885f1a8458280ed081f120483743f38a3e37b4808815510c6434464943ed8a3a1c521efc38925750f6e283845c82270e1c1b0852302250f5e198903084eb14cc24091a48273)))) (q (q (ReplayFast.packedGroup 6 0x1a0c3f490450c3213ca405c2ad071a2d5404486bd0422422a177c61f0e0e1864177882f04050e2e39b924c836b090c4054187855a0e2c0cb81b5047e0d8c72e81868ef30ce419582de89c31de4270481d847a0de2406cc2f1a8e30da1f2c63107c91c6610487190605061e3418e4b11b602b40c39232812703fc049813e8687244456a424d86460d3c72182f5049a215208ec11d068601e2046c73d0119056e0ad8157000918fe31f803c90170e24877480781fa00ba054c209015248ea401ce770879200631890bc870b040c1c2443d86b6141c21e47ff82e64d023c3c78725891ff60b990f08ff72bec21c8ab88ff317346eb4087827e01fc04341f58ce600f2036c0870d9e099c132824100da07d401e47f788e632723f9cad9149d1f6623b8a9a8f9b015c3e645f1883617c2142c285152d198e1bb86628b831f6408a85c08dab1cbc36a4449871211223f8c36325350f9e29b83e688db0e0423640758dee01d23d5c3710f551fb611e881489e71cbc279431d869a0c72327c3710c9d01e61b180788fd70dbc1b9837115891f961b7837115811f8e152830c8fbb021c81147d997d60a645d045c18b821f5614e8b788fa300043e891d288c3206442e84608c9301341ea4461a4561182131d07d1476098a300c6010b8a1922078c5a305c503be07880ef09951f0e1638f34856f08f481e87c3041a0adc0fb47d18c12259a2fbc56b0bed1f3e1dd90228f9b44e492587148eaf07943ab45f188fe1df46a442b7856e00f22b9c5730be106c60d8878c8f8f3e2c13247c583ca363481143358d0a0cd22e9d1410ba5169e13385a704c11f062b0877c8f7711dc5fb47b986b606c443547b38816013420947b185362c823d5c37306da2b5a2efc5df0dd106be0d786e8880f142c2034259847a09623d4c4770ae91e9e40c881f0ec2195a371c6e3151d1e9654b87a38f32321a3d0c82f0d9d018603087148dc729842878aa088cb106c232884507a519561b3867f0ca9164e18985928bbf0d9c2ef86e30d9e1c523bbc77701ae00ba015c6f5047a00aa3cdc37123b11e6614d8c0a8f2711dc637478f86e6205c71b881e812f025c0ca477d8c42186c01e47778eee00ba3bdc683205117962ef85e500791dde03691c28ee30a6c5fb409583ca0254960476f8536303a3b6c34913111da614d8c0c8ec70acc0da475d997e136464e475b85362b0238cc69f0e320a3a3abc3bb23ea0b823a9c1e5204609943838d8c8e6718fc030444984121122386d19123d11bfe8db925d0df3185c05646e18e7620da36dc36701451b5682280ae8da741541ed43b7815e4cea102c5370726065c37983b700c6037c06b849705960812368c1f705210e9639783a48d9f187c30c803c8d671a0c66f466d8cda122a352c5170bfa264208cc52b0a120dfc9928725024e04649874657869e3b3c97b43018602195c8ef443fa2a6415421f466f86a6068a328c5d1200a205c29585070da9189e2b591b48baf1b9c0f086ec8b6b182474645ab830620d435b92bc8117022c6e0458d89721bd429d80750c4d161e0c6820489cb1eec27244618f0240021dac363032e0ab40c1838b255e39741da84608b0b37e42c1d16f259916061e98d428aff45ac8a945758a561d8c2e8456d8b721934280c637108214022b1c58f0cde214427045618dee42422afc1e51ffd15663bf8eac8aa707cc01e408b90761402002c0050115070600281c0802300140084501800a1f62272c005100513860028800899700143ad44bf800a1d4a258c64721ae125c0fb44ad8e6a417a08fc631023d126e6ac855088fb11c4176442f885e1c02203c5750232049c1ff4287855a25320d4c209050e03b40d442f98f1a1e3c3d787c905f10fce1b3800c840f14dc10343e78e5e411410343b78a4640a420d86230a06194474691a3095a16a484280170935081e39486b1040d0e9e1b181e5055a0f9a135d14b05b902ee05d826b20510e962dd808085e30bc466c43a38fbe216c1cc86d924e50bd61bf86f1200a219c17a87d287430ab44d44347869e3f1c7fe812e8647145c3bf885b0756215209ac51506fe069443c930c81431e34435899124321a7c0b98022800b0e8426a80051421002e0609162800b002c00283a1099a27ba002c407026a285c1d1800501421cbc071905d076e204c1a38983134226244b441358742149c1d0850b074e0e9423e87d7064612c440c878107e60ef409a44b18742142c002853f08ee06ec4534135826a001223ec0050742142c3bf881707e614fc23b8134880f0e8428583a7074a1bbc1ad840713ba149c3eb843d8efe205c42d87250d5214fa203c3a10a4e0d6c37783a10a160e9c1d287d70ada1dfc40b885b02aa1c9429f90110e060304238865d0c12413a1d1c7df0742142c1d383a3074a101c21e847d0e5e149c72c87d688fb0e8426689f6887b1f7c1d0850b074e0e9421e44078fc21e043ef83a10a160e9c1d283f3080e10f637785270fad101e3f287dd0fc21e0400280a10742142c4d9834d261a3fec29384d30182055429f89c708e246544f183bd026b06ec4584005800a2382050c005037a2382007c0a5027d00161d0852b0a160e9c1d28005001e1bbc1ad84e50faa1e24431901110be27ba002c0050dde003a002c0a1074a0e9c1d0850b0a561f544318135000a19748088a16826b) (ReplayFast.packedGroup 6 0xca40a94013802e004c0c543a585ee072a067cec707d23b0200dc0cf05b2070c00d42d981ba188c29185f285a321ac3c682d88567026489c42a181f24b520bcc2b302ca49b209bca650469033e06781c318fd03de15693050bde462c2e382d0819f0edc0678c5301ee4364664410186260a82067c179019e329c0808af102f203dc664813716c103de0bc80cf01e2329a074c3a501d2185c30e867904a603da1dbc1bb15e104060808539053d0eb61e48452836f0d9499e81b6874b346407486bf0d16190c07b43798e5e1c4c0718681236e0ca419390a30c2e02bc01e87270b8a1b921a3c7130dfd0cde29191a3108a1be214fc4830d2d03c629b810301e107ee1c8872f0e2607ec14f8329066e094c20e803c866f1cbc33990a283f715c432183b6823f1c4482c85a303a903c63238692819f0e54212801a816b0cc4036c3390562063a019c1bb158d006e653801b18fd009607f802e803706ec5788033003600940368247047a27fc6638b61069e144c2238c53026a390c06087032022408c30580b51861025607881630fe101b666383af17890096019871700361d243e4802516c214546638c0313761ab47378ca30e4a44cc32e8609086603040aa876b1d320994618907d05923e92012cb610a6214546638c03198a0dac1a384931862314c65c836303ca0ab41d6401b98fe2d840dd8033014a01b4067881d15e2314c2988515069a006c0128c31062616cc135864e803714c400d8cc4804b1a0c04a80f10ed6009414940cf86e606ec5e28af1019e14c428a932f0efe401490c81ad02e603b46e6813518a5006e00d8317023d04de22c837880db06ec019806d0f922bc4601925121761acc61886ad06ce09fc88081551972148434090ad096e1254367406d814a1f246018cc503f61dcc18b8c3118a64a2c09b820f06ce07941568b5505b619ec0b1806c83d3179c0f4823483eb1cbc0fa431b8a421c5441d824184823d2a04ec38d01390c0e047802e83df1adc0c280a50606082476a822b08920f7c07c81ef005d03c611e80f0856b0e3484592330ff21cb2149c16302d200ba135c17321a5085639787e90d06186436a86e681e302543ee403398fe06ec0198215199214540dd929705262bc43f28c0304d6314c66386ef069a14bc684817b0f1a4d0c3c0815510a203045b080f118620a9c18982f884d7331c71881d5198a0dac6188363055a07cc135919e85274a5c0dd874d15e21f94663852f0526314c6848663080a0c4c5b081e518610a4e1498cb90a1e30c41b184bb050e1ff2149c6b7047f14dc1c6872d0c76190417b882f0dd20ad42f38b60842b085464183af173d085627b87c91992417c28a87490f9234d46298215075e331a10acbc9156e328c0d2c78b1a1105de0f287ce819b08fc9534033806603340dd8177034a33240fad04506ce16ec1f383a50662085485381f50e1d085627486190d9e1c2c36a865a834b06ec6628af118a6134417e8cb9102630c20bbcbc515e205dc6294179978a0a5c60140cd806603347188cc8819b00cc0668367198a33240ea85670ad20cdc2688cb8819b2f14664905f0f8900ce019872f199100ce0dd8033019a05e456e8c811882145468482fd0f1a306c3c08b4306ce0c6a0bcc033198a06ec57880c718a503360dd80cd15ba2e7c6208177a3ba2b62066c74b037603343e48f830c8e040c1c88d5d034a194c6e8836505260a4496a8215041a0ce423581dd05be058c01740cd82ee03340678bc682ef033c5cf40cd819e2adc5c980c7862e198a019c823006633143a58c7f16c24a5c0dd80c7069a21443c087e1019a0c6461840cda5ee0e641b78abe818f202c15682411e9100ce3a5882318fe0d9c0dd834d198a2bc4297803302e60634327831918621d5c5b040338376331494b80cd069a21640638b6103762bc429789ff06de0d340608367048e0e34052875318620c6497b864f0fbe1f840bc8177200a1e0425f8d2722021d9c3da8cb900662ddc138852119da3ad43e985cf0fc521660608115180a254455f885906322f5c3a98b1e90b314bc1b892f70c9e1f7c0bb9005000a349a0e8c1cf03a21f4a411c74b0f92208c5b047c9978a1f16601829718fd1d66332835504dd07c60f8802e8bbb1aa421492828a1b0dcc2ee922c84471434111400d86ca003215ac6b705690bee8b78df883ff146425b41db83b613d200dc53106e21a8c18b8b05254203b44368871051e1f243b081ff00360bea2c8c35b0b21124e1ad90890926216a390c1e520461f148a583ba8d5b115c3bf41fb83f61f7c249c86721a90bfe56c8d9d0efd088e37884931fce48b20e0c27b0e4102d61a7826d06261db417f87df03fe401417a8223123a02d435687590381215e07690e286371d4c18d875690a70c4c33148518a2a4c32336c6a30cd91f1e13e84688ec71c1c69e86ce845b13247a74211847a0e243b1413783ca0844945822d026e171c8d8902281e30d8c0f290231fd61f1c19c80f080230504008484f8cca0c6418e484b86e64a9495a86570f1a4caa421c0cb026921062848ca2907719e434582028ac717ec2b14835848600ba419d05f17b120c68b792ee905b0a6c54c469d852e2ae22e0c5c10d3920ae57d8d7b181920a6344876a904f2b645bd4823820608241494821a6ae32f20f7c1ef04a513ce1b186f50e5e)) (q (ReplayFast.packedGroup 6 0x5f41c78197059608c4121849a818b0d9429d838f21ce076416f405b85060d941c787bb0d1a19ec129878a803f06f43b280068033041408582932571005615681831cd20a0c95c81050525001e6e4800701ce005416a901f1eb206441658f2303d6016c00c8689046a17ac3aa4019802a0b5400380e71eb20b2c791901f0322016c08881bd0a7a06cc08b83c5003d005680f80150ef23d0a00ac111002a142c343867704fa149c00c846880ab14f43a4401988e2067429f4015800e039c0de82d5203e3d64165801505c201540d94015837a149c08881b30cfa11a42388018800f001c0de838f032e14f400a811105aa407c3a481dd1ef6031413e867722820b843bc8f23067a0a2a0eec2d50836407c29c8111071e065c0108f4306720cac1a083bb0ef2467c16b84af0c8a43da025c2e1009607e490383ad0dd1067640c8781102e219c3da92cd163224445844015837a005480f86c3018a045c17081ed04fa4bcc0d94117837a19f40d940c58a7204448764015871e005408882d502fa06047a1832b0f75005600381bd071e044416a901f02fa060408b8691235a005419c832b07762eec55a8e8d083a031200cc50b033a14fa003c6f306ca001c15681831cd2345c88c8243042e0a4c16f400780321a0c0ee8f2305aa407c16587971ef6001c7ac44ff98e6244461e41dd80321a0c1b2838f02220b540be81810f75067640f876110321e0440b88670f6a4b340ce41b38a7a490426a84cd15260a745df40c5a482290426a80c4833b2c2c584848b162900661b286f3037a0e3c29e874b1026006429180e702220b547ac82cb1e460774346867b067209f414a820d09fe067438581b28a47204c1b286f30a4500661b2838f0a7a044416a8539203e3d0c0be818103220ce4121824507761eec017919f00322ad433d827d051e11a42e490ed18991be61ae86f8883f436464540d5848603e420f80d5017d1f3e20d86248f9311fc2094091812224aa3dcc36501c503ae34380ea8dbb1cbc3f440eb8dba094c07547839eaa131c7e942d78cee0b5c3dc46dd8d0e19dc36e87828f8b07b412947bba35a1a4419c88da8f7341dc0b74691906a46b2291c5230e220b5420d81b28bc7178c2f4803c8cfb1a4433e827c8367065c0d947b5946e244452142df871e065c8a7808905bd1e2e97a8d428f07094c6a1477d841a40223b3c35d0f05045e08b91ec8ecb14f441e43ad8ad6159c36440db8a3e106c07f80fb01b60eb401747578dea14dc8bc47538bd608d2049c4870125014621280510f02217456c885514a51c9e14c8ab88e2700440d5430381320c0a0d8c35b03611c3e06086608dff14a457e426b90b6218c802875f035609ac89945858a561614537446186c61182372cff9014a05cc96d469d8d3a2b7a25fc02317b108563408ce680471a4c0c382150dca2b04607802306ba12fc37cc28701411b561568e928047142c37f8ac10386133436a86f906fe14a486c881b0a7e1a7c40b9005243205cc0118be31a8e2f7237fcc111a8e133460046f98f7619cc60646e5842a09cc34946d594b6351c52a42738e6e1d9210ac693042a13345fe816d0d121dac5904215842a1a4c0c38ac10a562fac1b886b3200e0a2455a85c1014a4b6c0b981ab200a0c8c5bc42158d26061c1398c0d042a2b045f58c0f097e1eb40aa8ffb0d7f1dfc80288670a8a3fe225fd0d917bd09ce2378693030e1acc0b6900705121a2455a80a525b605cc1398ac317da3fe43c68781097e339c2698bf484e70a248038ab5014a4b6c0b9816d06ca038c037891f0a4e0abc0c5925315822fbc7fc878d200a1e0440b850b261a14fc06082728d6713345fe446f830e4142008c067002206820bac52b200a483c7fc81ad22c616cc0ba846e8d271354605446f807600120c3c46f030e06f45f546738a460232237c46f030e06f460e465989aa30da329c659057117be23b8c2a88df06ec0de8653030e17bc26a846e8cc7204c0b683630ead11be32d8c871c2205b41b1853b1d261a2470a8de905624c7c0b083d308dd196e2668c768ca706f42e045b58e4a215406085b4856b1adc15a45ef837617ba30ec4d509a6319a2f7c1870bde06f4301c4d5190d17be0de8187191617041da8a6f06fa142c62186af10361334269879318ee180c63245cf86c60a1a270c4772595061e0dd81868287050c27043ab8f0221741d544bf904e2fea0b3c363097d053e8ed8167029e464a2e3c48d05d9171614b8bcc87570eac420458189aa1e622b4d2c91d5906de2918623036d061e26a81871816061c14d856589aa2a5a1a8d2cd17a10c3636e8580830f15941a8818714be1a0c2668a8902da1dac51f418786a2159414d8bd90ef6061c18687bb0a164cd45ef8c0f0d5e206a2b2c5650ad22f622ddc781024e4c322b4c569076a16ec4248b211c1a134c2f58bf28b770d8c1ca853d181a303c3a48bdf097e24443dc8bfc8ad31f5452b45658aca0a6c52f456586a20a6c51f81e5200e13ce2668a88897f1a24749933f0dda1b9c1588f3c89270bb45414351872a1702186c39309e5070629886f106f608e41a88ad90efe401443387d3243224741528173061a1a7c0e044599bfa3a3a229c5170dde0c8c0e6926922c5107628f8564880b472c03a877c87cf0e3435b83df82fe47c21dbc3891d1d01ee03d8468802f) (q (ReplayFast.packedGroup 6 0x218c802875f06ed063e3c082f480fb045c15d818f05260a8403782df069a1274171807d073d0b8e26a8cd085bf142c1a683710a560aec0b6849d1b8a197416f870100fa0e6c42d42df89aa2f42150c293031e0aec08b849d05420d3416f82e30fc21e041cf8c5d018e334216fc2930576045c150834d06e2063c295849d0a162f3416f8ff9035a01f41b8852b05ea00441d189328543063c08b8019038605b429e86f30a420d94347881324260a843a542e396d2122c59b42a1872212e425b8ab50b4a13c427e849524f20b8c129872d23e60c0431483d701aa204407e84fa8527045c00c81c30a560a84156806f0712142c5d082930a7e0d04238861d06a2216c4318e8f0ebe11c456c82ed0eca31ca149c1170032070c15082ad00de0e2440b8e8f0eca0a4a150c1170032070c29582a10a160eb419e853f068211c430e83af05da135463843ad8a7a00640e1811710261d2c909868f06ca14840c7816d0c3a12e425b8f11156a13f424a808324f215447c1439f8a120dc4295832307370bd42d6407d82da1e24432807d24e50dde0d582f5a00a1bbc0d681d10021063e08b8019038605b429e80a5031e03e41bb839f05ea06540b98ff9200a0c8a17ac2f50fbe40141cd439f86e20b7c1cdcdb91ff103e615682091daa39a481d802f01f2090c40a43778a1614ac150833d0a7e11c430e819502e60d041a8885b200a06ac1bb84d518890d461ac8439085e31ba1a0c4d519190cf640b900505cb342462142a189aa2e8a0c7c1c302da1a3c4099213123e0b947f987790e960cc415882af03da094c0c782a1100d0bd662e848b19a10b7e80287df069a0b7c1d18bca85bf2f442458b98803314f40038117003200840e4828da00e07b40b686890ef20b941ae83831d260ac4157828283d705cc93791ce83b3142c2ea401980320a3408b816d0a7a0b5c0ec862d0e9a0d7416f8f45002a0ab476a8e6903d50b7e26a8c5b1a121e343c092cd152d0766003853d03b10b5e26a8bca852714f43a1876719150a3608b80070a7a0a34148cd4703910a3608b868f02da0064172891f1fe61de419882b1055e07b4141c27d0da109563fd8ae6846b43640e7c4cd18f9062605581598bd6104a08bc00703122ae408b81cf02b2045c0e78235031208ee11284cd21b22e42112c4cd1785012e1b8852b0a7a205c40c90050f0206ac7fd817302aa06540e480a5009507ee2668b9c839f051c0c4c007031204120d7c5eb035d06260c481fb022e09b41128235099a31440e78cbe846b0d9437980890f59073e378850b06e20d2c0ba877f0fbe4cbc98e92f7049605543cb82a50fb60c94438879113220bcc7fc41758a16101c1b88175039e0bd2112c189080e0d2c0fd852b022e0d9437984cd197632fc54484e309ba19b47fc8c9718a205cc0538089032906260fd852b022e13340c48c77038619cc54484e1194906261ab850b18ee32fc0e183831512006496283a10efe062462842138bca1ba20fdc117033605661c8872f0d061d3c0fd86dd09ce1cac7a386ec81ef056407b4117822e06762668bbc822f067408b41eb83d600ba0dac0a70dfa09ac951419d836a089410c8213099a0672118c0112431067663b8cbf064609340ce8c50844b06d40e184f28427084c10cc4cd1979084e1d784f301e207e62668ca483bb133465d41d98ece07220dac19b022e06d420381d9099a48dc5ce41d9880e13345ce8bc31782436437c8b90836b045c0d99237022e06cc28592c50f021dfc8028d09099a32fc0508c508367101c32d419d855a0eda08bc007020b133457540eb89ca4b5a062c29305b5006600c80c501d605b4909868f09560b82075c53d01d6135454940f7a432001448e40eb803203143798365022e03dc26a8147259a1dfc8028d0918b503160ce819b018a142c075800709a6135454e8a2f14e229fc1d78105150e29a4176817b08e2084a062c19b02da06740d980c5020a371432e84d51bc20d448ee8c60836706740cd816d000e371432e84d51bc22bfa0cec19b02da067406281051b8a19740d2c4d517a22e5c0d29010833b001c26a8aba8337133426a8cba828f133426a8bbe820b0d74082801881ef001c07b4117855a022490140ef81de08ea082c2ad240903ae1ca80c480fb19746e2405b82f6193a00cc0190de614f4003908100b601f40b6808901ee330c26690d9166501f60038019032a03ac03e40f7954e136c556407d8a7a001c03e40eb8a7a42040378f45156a072407b80ea803314f4003908100b603141c1801880fb420400991d106620abc03e40eb88224c82062c53d000e0722044c2ad1cd20054149405b800e14f402d82550391016e02d853d000e42041c887650112058c0b4905f0c8e3e0c1cd8fe10d220a3c19c82191aa611ac6c1408980b614f40039081072206543238f8320da0a3419c801323a101f6009818b23a2494c03e8f8080b714f400382ad1cd2420437a80150526467c7a28f830092051a00cc743073d00560cd81b4800f06ec00a8007022200642d5838f050606040c682e10ef246b47bd801f85220a2c31e8225015e1ba200cc67701d500560038015037a14f40888e88802b001c00f8365002a0064141817d0302063402d80c51a86190c31e808905be0b8415887c4818b0a0c0c683651aa647cc06281051e461df404441058302) (ReplayFast.packedGroup 6 0x407c16a80e7029a06040be8f59005e05643a6816f146a11a20b7c521078a48c425a415987261bd40cb872f02b21ac435a836909720f2c0b7415982b208cc6a141a5837a06920f5c1970a7601d41c981eb0d0a0c3410341eb832e147c3ab84970726163408b8586834b018c8fd81bb0b8105661198546829f3a348304147889e14fa0a1ca73004229aa03fc53f09a611c4249406380c6149c0dd800700fe06f4091814308a211dc9658b8482872ed414e8c6e824732c45e787d9259501fe0dd8007037a2a6c52f8a4f14de008414b8a671b92295a031c1bd00c6048c03f8b95053a310a03fc1bb00fd048e0de80630376299c03fcdc90b81018e0dd81bd00c601fc0918603053a0b5a091c4d5153e0084538407f80c606ec0de804b05ce001c29e807e80c7065c29c804b00ea0b9c003818705aa05f415c865905aa06441c781970a7201d40de806306d2453c09183bf08fe179420a412385aa04441c781970a7201d401a834504860b2c0a3811681cb13542698a7e80ff048c2e04063832e14e403a86f30d02018c08b8577029e3de41938333058242b42db8143089612e48e18193013648c4072807e829f1bcc29c81970d02045c2bb818d059612e40a1832b2386111434b4143a15a110c2db4123832e14e403a81bd071e044416a901f02fa0ae40a1874906d2048c0a3c68504fa43b2091cce70972048c37685d7078e17840b74143a03e0b54088841b0a72147c0cb86f30d02045c25c82cb078e3d642228320822f05ac1e484b8811b134c64c408398ba351c621407d8626114a036c0a7077e1234206404b899a012c26681bb15120a745de4055800e2e12025c1bd18ed00864888ffd0ed900660cc84970ead001e28582bb000e00640108187009500660e1835d00da1efc1ae82bb000e008c00c8239004201b40c3808300aa3a4c57d82a50dde0d6457e837d0f0e28b202ac2bb000e1334010818715d5012e34e802280330064010c50b011a015403e82bb000e1334269804b00460dec0368527029e0084150817303561e34802885d102e0a5c29f8c8908e20d44632407d8576001c2378055828e023403e811705ce056415d8007099a134c011823900960dec2938ae100aa0ebc14990110e061974308860d052e1bbc0258ae10576001c011837b00da149c0d28c7700420a840b981ab224a4d0c3c686ab0d4e0aa40a187ae834b31f46398d0118d5015615d800700460a5c269804b00da4c9c63486890042015474c41598576001c03e846e822f0aec00380230096023403e84cd00da14f43a4811702da1a2401086e71d321bb431c85e124ca464a03ec08d00960aec03680070046056426681c306ba0ab4749807d151a1be454741598576001c266835d011a012c036802302b23a4c15281c304720dec0d286ef06b21ebc3c68d091bca299a0d2c07d262231720acc07d03862a22046c04b0576001c011837b00da149c046815909761adc0b981ab09a61e3442e81a503d617149398b13175607ee32e81ca83d707ec5cd85af004106961ae838a82b30234025806d02b2134c266853d0e922ef434480211d322eaa0acc2ad009601b41ae8e93099a089437c8bc0811b023402582bb000e008c1bd806d0a4e061c29e814709a606740b6868900422e840e482a102e606ac80285c5087a2eac6738bb4828f09cc036408d979e43645ca404b8a160aec003802300da020c02584cd09a6051c046806f029f0a5c63b41478d060d943dc872f0f3a1d3c36e86ed09ce3d1c3958331262e236c6d2829718c5023602583570576001c011806d0106133411c808d06f6149c08b8021123e0a84152817303561e343d786f1052e322a08bc297046a30fa025c4cd009601bc5de404b89a601b4025879d04763c445c690d9175d012e266808300da2e8402587b91779012e046808300da1a0c15d80070a4e061c025853f08e208ec0108639014a0562046c2bb000e11bc041c06d011a13bc27386730e7a0ea434186f30dce1bb47148f47089a020c31485790c0a11b4364406d8576001c0c3801f0576001c26a8147022e008c03682d7034a053c14b81ea834b13540d241eb8c3a0ebc2e38c70834b0a5c64641478386045c03682bb000e1354285835d00460dec0b6849d0a4e051c99f865d029e2f441ad82932021051e26a8147029f01f454b414789aa142c26981a514a22eb432e87a919ce2eda08bc2bb000e008c036811705ae0a5c26a806f0c3a311478888311a11045e0e182bb00da01bc347800700460dec0b6852709aa134c6e281eb03561e348028781102e142c036852705ae14fc14292cd1e2229fa036c06d0576001c011814709aa13340e1829718f103e629b829e80fb160c6f2406d828e0aec003802309aa14f414c8a9280330aec00381871571001e08b806d0042401c0f6816d0d124c7c3bc80070a7a01f400c81c3054203e4105818b029e18e42f58e99211a1d2431580af0d62094c3034019800e14f43cf8007022e01b40108019051a2b7a03ec02102da01bc14887970542082c980406d8032001c00fc4d515f1006608b801900fa008410582a101f2401c0f6816d0d121de40e1800700da062c157814f1d2618e41938e990a7a1d24081801e841705b4344877901fa082c931828b06623a4a036d2130f2e0cc4157928d00d90b7e26a8cb28543029496d429390b6))))) (q (q (q (ReplayFast.packedGroup 6 0x44c5da417f82962e22089c05509a6044c0918bab08fe0bb45e6414f877e455433781550182074c67385a3029d05f6238853f10321e0442e817c80ab048c08980551a8e0b5a0bcc70f0cdd048e0a3817f02f2048c26a82850349074e67391ef092a1a520bfc123022605fc0e9847f05da0b8a0e9c1130a3e05e4285812302fe01540e9866101824cbc3bf84d50342334a0d2c50b0a5614fc40c878115b232b2091c05502260194091417d8b6a1642091c179022601546a3817f0a56051c0be81a5259a4b2c3bf847105da068409141a582f2044c0bf80551a8e051c0be83af150a067623f82ec82fb2a64966817d19a9019639b806482ff0234269817900aa05fc966877f200a17445f99237034232720bfc14709a629f20bcc1130096051c0bc817f145a2bec2a783af0c121f3c573417f80aa044c0258d47003d05e6025820a8227044c0ce40efa00a0dfc48e80ef0fa5056e23b92c88227001c266817902b630bc089850b259a1e2465e8cbb10ca203a089c4cd02b6012c02a8aeb0a5605fc96584770a6e044c652417f80961334575815b197e4b340bec1a10efd05e6266814700aa012c5448aeb259a1dfc80281a10ba232fc91b8bfc82b713340a38a88829b219c93f414783860152084c343160103ee3098c8881f3141c29f8477149d03c61898aa2815306843ef406389aa2bb2030c0ad0299015602a806101da012c03180a902062b7c2958beb06f606b43c6878101f1018e02a80610096001c0318ba115be3074644852b0a1e31dc0788a6f259611c423c82ed18c903c628f80db02de006420f8c4280c7015403080ed0096001c5d08adf183a03c463b80630b0a2fac26984d5021e04246328c8701360852078d10109b61dfc6439005065e247464540db8906036a031c0ff01f6120c031809b01b6125c078861c80c7120c07d80ff01b6026c1df849720c10156025853d03920184076814702b6040c2958371035a1e3480287df02f21e0428583ff00aa195c88091d902fa2ef45e585210f023fec0aa850b261a1a0403184b709222ed45e7842925ad05e63c08ad9052e2fda0adc52b01da0dc40d6878d200a1f7c3c8810302b6040c1b8852b01da06b480287df0f1a015432b91d902fa05e45e5417d8b8a2dea0bcc52b01da0dc40d6878d0f02142c1ff805522023fec0aa8471177a036c24b80f082b7142c3c0930d06e20d3497e8ffb02b60a5c12584bf2202476415e83250de212f46068bfd06f2303a0b7c17f02f1056e28583aa82a74404577414780c2012c081817c826f4ad4318845c81c711dc0a340a997422b7c2958a6f0f264b2a030c04b0a7a01840e4407d86da01f2036c3ff04f64c52007c50b1ff64c340aa80c1001e04fc0478099032200bc0bc849702a60cc419c91ac80c30184054852b026e01b45d08beb18de0dec1d78ad919121dfc80288670356135468484c9190e310c4c887f51915018e071832700c501b6030806d02b504de054806102b62e840368c6f075e2b64644877f200a219c26a8c871fae05d4645406d89a601b463240f997422b6463740f18d02464a06ac4f109fa0c82054c04b15be01860ad8061015203540788bcf0a6e001c5c284d509a6214c5e58bab172a121c35b809d084219041d28b1281e32de428586ad261a030458980a509a62eac243813e81ab056c03080a901e203e426a84d301aa029c2438297000e12fc5fb8c0b10a604dc1d787f5181903c60788297181e2fdc35f8ad881e3134c241820701ab0a5c5f940a980c203540788007170a1354269885317962eac5ca80a9162503c6003853d09aa134c0788853034a05bc7eb8d35189e0ebc62e416f89aa32b40b78ad90efe2da480285ed1b99069600384d509a603c442981a5014e121c1128cad19a60bfc0b7422590a604dc0548b6d05fe2d6209bc137166d069664a8c9d05fe311a078cc2b186e309456c877f165640140548d09182d0356030815b01e203520b7c4d5022f214c62d408d89aa023206ac1a509aa134c06a8117014e0efc2e3848d082a33442f58b6a822f09b41b8852b193a326c0b792a5188e1c645a640d589a6135406a8483040e142c1368c9d193205bc3408117188d069600384d300da309208bc117029a1a7c19b931901822e944354061809605f40ad804b000e2b2455c81a515ce0ebc56c8afb0f0214843f0876d15562b4c0528209102a4b74700828f065609147a380608417134c57141a589a60692103c0a703df0efc20641a580da2b8a0adc15b0cb50686802886702eb151490c416f869a1db40ba87de80fb0d34153807c80b70c4c02d415b833a05bc0d081a506e204542668ca5052e29145ae8bfd06320c4c0ad8cbb18a207bc65f41a182de06940d08bbd0a1614ac003910109b613643c088190a7e11c45898bcb1756029409b41a1899a081c07881a0840f05bc0d284cd022a32fc0ad81a1852e2ff20adc9eb069a142c1b8852b04da081c3ef87e1200a1e047fc81ad0342056c0d142078eda2d7462889a9067220520d2c007030b133461741378bd604dc824416f8096001c5648aeb2202136c26c87810fc22ae40b7876d15562b4c57180a915f105f634e8ac082df0a5c5604159818219ba0a6c18507120f7c017404b837a012a031c72f0d020c4410385a50971012e0dd853d000e012c03181a50b823e0c323905f0222) (ReplayFast.packedGroup 6 0x654052808f013200bc0b7821518710016002801308e2024c05780a7009602fc2668b5c815f1334043c4d3192d004e025809306ce42b430c800508e207d400980a7007b03c40b58165004a0634234915d010d004e025809306ce42b430c861f0d0211c40fa81a701fa084424b8495226e009401e80ed013205ac5828195048e1a7c00986e9236242ec42340058126012c0fa852b0a16045429f8817103202bc80287811ff23fec0b98155094e14ac285853f10321e047fd930d0076205c8028ff902820ffc002806d0eb900164aa800482bf055465e8b6b02be05dc61c415390321e047fd84bf01b6057c5ff413d8ba615cc34d411b902e206480287811ff2046c7fd40db90321e047fd8817200a3fe442e8371069a14ac28582352022129417a40bf83d21d4c82481e707a9003e025823d012614ac28583ff0a7e03b440b8819200a1e047fc930d1ff605cc0608155032a129c04c813d01b602fc00740db89f213ac19a931e815f012c0498367215a188c3408817103240143c08ff91ff605cc0aa84b9032a129c15940198a6e0374241851f23960064422861b01b602bc6e1864107a6101419d922081e31a0429084b9096e0f1424b8025226d002e0dd800b15bd02d611e83670d021b6c29090ad04c608443b186452461002e0258093035e040c94b823d0a7a002c05a80dd05b2120c3a4813f035202940478099014e06440c985d70eee403c90891d704c213a400b40b5801606bc05a850b014e040c243813f01824c343c488650f021f84025823d037603c457d8ca315d6143c3048ac91ffe497c20640f180960e14569876d1592025455540b5809606bc94b81bb0dfe012c04981af0376094c0058103252e08f4285853d0a7e20643c0930d018202d43a480f1040e0dcc5ea881b0c621a7c1479063064e098484c86ea81e320643c0824b02a502d6285804b012606ec129853f10321e047fd8155261a0304081823d06ce0e142d3826701e202d43cb40f19592207c3b088190f0244043b68ace8017012c04981af02064a5c29e800b01ba0b64241851f0cc204fc3a48845014a175c33a87c68017149c29e804b012606bc08192970376142c0e980a7090e04fc060930d0f122194005874915f6404432e8e991555002e28580a70206121c09f80c1261a1dfc433804b252e06ec0498367070a002c85687ab04be401c3a9846901e218c41248aca83a7012c11e80930a16094c29f88190f02090c7fd8155048e2bea0d7c1af00960b640dd823b03a606ec57584d915c5074e02581af01ba06ec330820a835f06ec56f81bb020a149c049804b037606bc13980a7019a089456081d300962b240b686890ed62aaa0e9c04b0df608e4573843b0fc22aac3b6923b0bd64aa4569820f03a50896049804b037606bc37d853d0e920a2c0b3822485171fac5608afd0a1608d429f92a50dde0d3498c8ae70982177412c916284e7142c121825308c5096e1b18e9284b30d3411b80c90efe216c7238ffa846f0af415f8dec835f06ec08281bb15f6024c02581bb03ea1a04290823704b21dfc4338afd035e2aaa12cc487014e142c9868ffb0182055409f84b9096e0f1424b8024846f012c0dd809303ea1fac2858639044a149c11b853f04a72b9c2398ae2846f012c1b390ad0d020d3440b8819103e1e043b08ffb0732055416282bd0592091c11b825b1ba61f4a125c1bb0a1e2baa121c04b0f0221745ab82431ff5091e1b3868104c612e2121d01120fa34aa11dcafb0b8e041211cc50b0a7e08e457d8461159108e61b7850b0a7e08d457d4215903e08d43b0876d1675024e285804b011a029c049821509aa121c94b8103027e070c06084690c62321c986877f10ce4ad466941dd847630da08bcc1d0cda305a005c48702060e1409f87ab0015024e0e184d5190e023424384d50126045c11c8243195a334417681dc8487085429584d5186e334421e84cd16d240143728cba8473045c26a804b186e133465d866316d1045e10a8693011a121c26a80a7022e08e411dccad19a20bb42878cba84730d341bd852b0a163344377843d200a0c5411981ad202209c415f87d2822f085426a804b022e047c0ee4093869a1a4c10a84d5011a142c29e874b012608ec669806d0d5a090c11c8cd0848b26ec3544243995a33442e381dc8477135461b881303b9024e025808d014e0854349837b062a0c4c24380cd09aa142c6698c5b0d5a13349868cbb018205bc049802f078a103211cc9bb0d524c3210ac4d5042908d61a988191a62207a119c85b10c640143af81ad08b619ba112c1bb1591063e0c787e0842b06ec57c40298a52142c01442118a4212dc3e684b2840f2c0c7328aca81930df437880c8804b0334012409d8d6e027431d864105ee20bc10941e38a121bbc1b8852b06920ffc29f82711032207c3d7885d0ec239bc15f92f683a70f9c01741a9820608f41b180dd0352169c811813f04fa029c33b85d68353040c2418468823f0d9c290811f05de0d9c18d40fd8fee32c207cc58901f1024607e80908033147c00c41a5833208420a8c19704b1048e123812281a7054432940238576008a066c0d3019905fe1c881a8828f0dd417c41138a6e119207cc339060101562cb81e280a311dc96491528097012c091814700aa001c55c852b022603e440c878100a2454c0bf41138246)) (q (ReplayFast.packedGroup 6 0xae32383911e8100160028075000e35ec049401586c6005404482ad1e8a39a40f840058012012c03a800514be00ac2038d7b159100ae002802b183902761b19293056901d60048005030e01d2002c093000a02da032c2350a7d0016025852700ca35ec28580bd015e07ac00280510ee10016032802b000a149c5428a5706de08d429f81d9087602743f0876d14cd02be0158005009602f42668d7b15120a6c05740bd809601940fa802b000a069c416882a816f024c0158065016e07ac32d40b78056001405b8527016102de015804b00ca07d464440b18a1229bc0288c6e81330a7455c40658012012c03a819b00ca08140cd8075009600ac26a80b50a16019429082bb0122207c3b0876d01621e6404c8c5a81630194048881f0ec21db426a80b0816b149c2858a7101c631c2058c11f14d102a67568c4e814f3ab45fb4099847a3b9c1b38393032e493c0d2856102161b3c38a83b91a81024e004807580564142032c06500561d92032c06505c600ac00284d50a4e142403a8565053601445fc407580ca0b8c01580050b02133426a85270a122964545836f046a14fc23e80e480cb180c015c009009601946bd806500960d7c91b8f830c8e01d421a87d101f200aa048c52709aa0a1429f403f8846082401f4087847a0d7c82591d30f8101d611e835f070e1bd429b85d91f06191c087843505460adc10d81fd017a188424740658a860192033c41b00ea11fc99c85f080cb06f4025806506be1efc349406580ca019c025835f0f7e007c041c5270a1201442ba847109aa02340cd82ed1959019600484d5099a2a5c0328a8880cf13542668cd100ca32f201ec4d5145d00662e4830e802f02b4375401388ee2b9a007cd0902f60d2418982a7028d002e802886708b206b414092b48013070c002c0170096003c002800b252e040c00480a7090e04fc06080130e4a322c3bf90051cee0b92009c0051912012c0079297000a322c025800f070a024c002800b21b2020a007c0050cb6012c00980050016024c95984830032472c3048c8b0a56003c42d88551911004e0098017800a196a009c09300120014005852b0a16012c00b80131916027419e853f19120b943c6843b18dd004e0fa8012802f0024002809300961c5c0098017191100be86c8c3c802f002c1bf8717012614ac29e81b50d3e44944c8817310d616c42534013890e029c1b390ad0c3200f2004c0050011003e1bf900510ce06b442b92b48013134c63240058016024c025853d000a4a5c0818009001e037416c8483027e1d240528099014e06a42eb900f027a188422a400f8096024c08192970a16004c0538487027e030405f930d0efe219c0074013802e012c94b8013099a14ac0258ca5197e200c65e401780960e14009c04b252e0d3428584cd0a5631446528c97197e1e3c2ed40098096024c0028103252e08f4066800b0a7a002406e82d90836120c28f8661027e1d2442291d7006a06440c980a5011e02640d48eed01aa00bc00b82608013012c0819297019a142c00480a7090e04fc060930d0efe40144338ff902e6129c04d8091001f11a431892b516d90026025809302064a5c295850b016a002412180db10d61e3429f817501f900260078caf08e6326a002c00b000a004c004809307b2012c24182d901ba1094295850b0246045410c80a908f6202441c884d099a10941b8834d0d96019c14990111946163c06c4067814e120c06e842506e24a944298c5104d64044651865d0cd218246e086150be6482495a85f909d20f0465f80ad025a080a004c01300960014241841b05b2002c1b8852b00ce00243ae8537010e06c40d680ed08cd0026005804b0126001400982d900ce02bc29e87170d5a26ec3a48ffb202219742528009192d02be25f850f17f902a6295850b00960ffc29f80ed0f4e04fc23080a51655019e64d84d91979004e025800509060b6406e800b093a19848e5860906e20d34295850b00261bbc42a81cd10b60a4c11b900504661f4c0d680a504e22c82009c4d319350016005806703f2001400980a9014e0dc4295850b04321bbc21d843d0f1a3fe41358ca3084e0502054c0a9192a136465240a988e6133464b40678016004c0028093015e019c05483710a56012c6578cb1013a313c0bd8853268630ac5ac81551051027629b809c8153012c29e87170e92059c5fb8c2b195e02a442540678126002c0028013015e0f6424e847106e20d34295850b009602c4078806702361bbc21d8293087a1e346518ff9035a02dc0a0c4c30fad046e61c816d0d121dac5b54067814e0dc41a6852b0126046c377843b087a1e3418a80670359046e66a853710a6027462e40f1814e0dc429580930a1612fc6078c0d10a62f7c11986b7202207ec59040b18016004c0498005015e029c1a6850b0a7a1c5c3a480b10d5a4c347fd824502aa2dac2f5923b0dd6444425340b18a5630340d0843c815f18e405784d3192902be1b8834d0a5611cc64d8c2517e61bbc21d843d0f1a1f840d692fd00cf09c411b87d28027001402580cd06e20d34295850b07fe14fc40b8819103e40143c0885d0ec23fe49868ffb25fa019c0a080c1007602c4009815304e2057c37781e320220bd40e887d30cbe132c17582aa8027024c295850b0a7e046c40c87811ff6055440b90051ff205cc1b886390486) (q (ReplayFast.packedGroup 6 0x12c005801f19821c240de80628053135428584d30a4e012c0058005198632840148cd705da3dc42389328805f1354293850b003e00bc2128083190e334404681dd06e611c4032402f8a160244643802906e608d46684029800a2a7c0618cd6803f002400f836100160e0c94c802f09aa007c005804b000a020c28580290c46412c0de80c10cde1dfc43381a1021100a600f84d50096002c041823d070606f4014402f89aa007c005804b047a0e0c0d28d91037a020c014902901361d1c33c868b041201741414029850a00a4517845115d1007e004805b003e00bc02584d5099a00840378c51256602d42288c4e816b0084533406f8042316a017c0b5003e016c005804b0cb6148434092b3005e054406980da805f02dc228802f00dd02de53190d9144d016e004805a815b1dfc0ac405b8a16002c1c4801f00960d9c11e84d3016e02fc0728521256642b434086550c3202b441782130d9e4d4410b805b01c62b8a072c00b099a2a242038dc9020902fe02584d306ce196c29090ad0d02195430c80ad105e084c63240b789aa012c00f80b5033602ec2908373001608f41b3850b0712001429e874b050a1c4482c8bd50cf2200436740b589aa012c91f80bb0169007e00480bf09aa133400f84cd09aa02fc005804b010603940a880d3016e148434080dba03e12da05bc005197d020e0028cd2803f149c05b804b003e4acc06d8082803f001400f8c7c817f02fc0058dc901cb001457e40bf8a56012c26680bf01b7101c04940bf800a020c05d8c7c816f00146478407153d02be10b86810f4242b204dc361000a012c11e82792052188c9678d4104a23d8c2248698812f004c1b9800b17aa18c42118aaa80df001456d8acd213e0f6a02dc00b262a41cc1ff401f8a4e00141a4805b18bd002e05f806f0136002c00f8187015e00845ef809709a62fca057c01f17d5026e00f86b280df02dc00fc0bf00de0a6c03780db0016007c0c3809b0cb6109428481230a5226ac05784d30a7e11f463240af86aa0df440b881910ce217438f80af0e39036e14d80da81c7060c18740db81b6012c32d8c890177001429e80ba81b70a6c04dc01f0016061c03fc45118dd01be03f806e812f4abc0c1816f021a041c04d809680ff002c0c386fb003e0df40048529000a14f453787490042299c95281830e3a0964116406f803e002426a800b030e29bc54c8a970042299c957810d020e1334544868102de026c95c8161009a12e200fc00b037a01bc0058187003e03641b7829b0012149c28486fb05760014371823500fd03660028c8a81870014293850900a232d2041c0050012020c53a401f80de012c00480d901860a6c0028aa12566007a06cc00b01b206f402580050a7a02ec64840d9817e00140e7406f80de0a6c06ac0090125030e14d8005099a2a3a05fc1bd001501be00280090a4e002c0c3806f037a020e0028009260631cc285815b0cdd01be0de8a7480170024005406d8a1201445744023899a28aa00fc00509aa2a7a005c00b00462b04037806d003e2bec284851f084a001457e837d0a52237402580a90a7e206c04188190d5e2b242e78ad2815311c423c808b85da2b8a041c35b0a120df4294853f17aa206c40c86350c661a9c3c0885d0b22068c8088491018619a4075401f80da002c0118ac100de1c9c959801e80df002c0028afd00462b9c041806d0016001457e802300262b041be8ae70a0e206c3578ad300de11445644083887e2bea036c00b0209008e516800b8016001c1b1802306f601b42e886510f1a1e443c0885d10de1334269808b21b248b405480bf0a9a020c7498289055a1662041c08319a102fe32885d10f2221bc266878d0f022174269808b21b20dec91680a9000e0d8c6288cbb0ef60a1c65e40a9800e0d8c6278ca50daa32b2045c007000a32c465f8c9d02da15341df91ef0b6a3352036c00b000a2a6c86c8a67055a001c1b184d5152e3a4c279400b801601b404580a9099a2ff405f8119181902fe26a8c0b2566012a054c0b70117142c03685d10f2221bc05f92b501e62c143c6800b0aea11e405484710c6618d4378852b0246012c35384c10f7a105c045862325663524046408b88e221740458c39184a0d6c217408b88e221743c0837b084a03541aa870110aa0aa404540d59936056485840a98ba21e4443792b50c6618d40798b050f1a21742128123009613340cd86a7185e27ac06a8cbd06aa02a206ac279036502fe036800b000a30ec28585d10f1a1e04002857508f232740bc80bd800a133465f406d801601b454c84cd1512134c0ce8a7c80db135454b804b256613ca005c00b00da02dc5fb8451097d02de0028c0e80db00142e8865101e61e343c8885d10de01b42848cb11856276458292b506aa048c057c6a70d5618cc054c7010e06022e334808a80db03cc328806d160a32bc34f86af0d421334269804b189e32b46528c9506ce028c3408521105e177a036c651000a32c2005ca57150a02a41bd806d0a56024c86c86ef14be299c1aa8381001610f2036c4d5152e142437d80050a7a29bc3a4809300da26ec9a892730cba3a6451f40a994ae135454c8a97015229bc6a384f281532a1402583670a0e024c86c84cd00da2a249a890ad0d021864533861f015a072c51f4093800a2a6a044c48b152d01d653380a91885) (ReplayFast.packedGroup 6 0x1464040eb800a2f12072c0051551038e0028b3481bf00145a140db800a2d9206cc00516cd035e0028b6281ab00145f440d3800a329a064c0051971030e0028c52817f001466240bd800a2bd205dc005190902e60028af6816f001466440b5800a333a058c005199902be00281c7186101860328005093a30c44b88a5f015a2b2429780af183a027c1b8834d186e1cec39a8c3900c230ec28b86a5052617f435586a72022158c95a40af800a14bc61889710e7e1ce43a08c39187630dc1ad851706fe1a849168b0510d621bc3c087910e2502b600281bf1861027e0328005183a30c404f8c3b0e62297c14e8b85165602b401f829b17b102b660e80c7182d00fe00e803f256240f2054c29d1709027e08b8c1d14be0a6c14e8bd9170a111c595409b983a297c28885fc812f05b434784b6803b00743f68ed503ed0076211801d0412079c13291ab0b36027c117401d8fda007412e82090456024e05c812b252902461b98504803b108c3f68209047a040c05c801d059a440c94a83b903ce46ac2cd822e811b166c8d5408b800a071464140878a3a1cec2a540838722209203fc00518fe00ce00281c50036331c002806f038a00cc0dd8c3115e2214c62986b7047e0014618850f197101be00281c50036331c0dd806f00eb00145b0406f800a332403a806f000a00846294075800a46bc036807b000a4a94052852d25421a7c24f8075180501ee0028af080eb14b41a6826b0d5a212c80891330fbe0b0c064406f800a2b1c86c8c1480c30d345648c390a2e0a4c42a4033800a018401981c50376001400d806d00de01d40028d5d109d01be002801b00da01bc18c807b15ea0014297837100360d2c97e864f0fbe05cc8028d2701da37345b2407b800a0c6481388650ec24bf4578407595ea0bf462b406f800a006c0378297180d01be0028db5109d01b60028c30806700140198061838a3312019c00500c200cc0e28cc68067019401981c50376001418c902710ca1d8497e8ab715ee213c94b8db480c749140314065800a0714618406386e2145c1a692fd0c9e063c3ef4033800a01840e280330ee63312019c00506e625ac6198c350d4214b4916850d10d621bc3c0879100660d6c28b83730e262c12030c005038a006a02dcdcd0b81014601e8c86809701ec835402d800a00b201ec29d179500de2998502805f0dcc9164029800a31fa011c00502b9004e0028a9080170014604927f180900260028670800f300c002c013000e002c0118363005e00f41b980051ee221ac1f28248800b00bc01e83730a16012c00289110d5e21ac2dd881a800b00bc0258013000e002c11e800900460e3c0148037000a14f462e81b7189e1b4c03a404b807a142c0178013000e002c11e8023071e00a4025891110d61e0498680c120463d0a025c01309aa001c005823d0012008c1c7802906c629ac53486f30d0637c46f4814905aa407c0c0876b0f7500f60098007001600dc002853d007a1bec3a484d50cb6059c643403d8026001c0058037191200f4285802f0026001c005823d00460e3c01481970a4e00dc002853d036e1e4c29f88171032219c3c0891109fe41941de8155063e13545ea881b02220b5462286310d3e060434182950dd237a418582e0807b004c003800b001200dc537402f8026001c0058037000a14f401786fb0e92135405e816719a500be0028cd5005e142c00985270012001c0058037000a14f40db80d519621f642b4402f8026001c005803701b100a61b183b51a2e060c3e585892225008e0098009000e002c01b9050803f1bcc0d280148027002401780290026149c011803d087e30ac00f84d3184900be0098c39005200bc24e801309aa2032017c013004600f461c85270096142c0148013017617bc29f881710ce00bc4888c16807b004c52f402f8096002c0178dc900262b22017c36700160e24433823d0026264493f840724b61a7c0578c1e8053004c0c240238026001461d40138012004a00fc51f0a160142009c01f0016012c29384cd09a6142c017801300460d7c0de80290e123dc44358819122214fc238808b00c500a657d800b0706142c86c81a120061dfc62e82170cde03040434023803e00a40178013004600f428584d3099a149c005806106e6008420382350a7e018c02d80a91b92311a031cc511b922baa030c4d30cb6016c632403d80163224010840715f6372462e402389a61334025800b007a06f403087091452016c01140618a16134c2668a8d150228c40d080ad0cc100f601e8a8900b629f201ec04b00162a3454081430f9e1984310861b01be035c0304013805e142c293804b003e002c01e806300ca0d7c3848f71037a2064009853e80cb00bc03184510a16012c005807f0042101c6278dc9012d018e00f802f007a012c00580630e1206f45164063803e00bc01e8527001614f40588e73016900f654c8451195d00be01e802f09a6001405e8c9d00b7147c285852700a30efc0be82ec807b007c0028cd4805f0d4c2858527003e0014017809300a232c2017c005196e2a840ad81b8805300bc00f800b00960d7c29384d509a6142c014805b007a018c7b888190a7e11c4176808c80c7327c0a7877f034206f457f403d8016012c1af802909aa149c0318709007a06f4036403d837a00f2031c2df08a22a7202dc4cd09aa)))) (q (q (ReplayFast.packedGroup 6 0x15c435c8019002d003e0098a6f06e200440078a97109e0c6417e84d11532299c544873100ee293c2e080e9148a2a12007c0130a6a004402f873514ce04cc900869f15121ca4041832714ae028c00786ef153100460198a3f011e293c03080111536022c54b866d14ce0ab40428a99069a0e845aa840314ae1a3c0aa86ad203a2a22047c0111536022c54b866d14ce018451f83a1052e295a008c013038e29bc0088061011e022c54b868f09a22a22047c03300260184047801180222a62047c51d0b15022e030801303be021454c4089802229ba042c011006729bc0e38012802300441b88395010a004c287884f15122a5c0478a9b0a6a46844298a668023145c1ad8061013e01841b8839500261e340088a890a5e06ac0d6817301da00cc54d8f2d00be2a5c86e8a3f02aa100c02d40338f1a0dc43f0852f035605cc4358395013a0b4438e808914ae1a7c9068a66802314bc1b881ab02e606b40098519093a0184042851706b6228c7968293002205b4808877f0066065432e809b0a963fcc54d839d072e4be2042c51706b6004c0458a9b0e6a1ce454b8a6f06d60184050878d0fc204bc5338a3f0a5e05fc2e08085080605b454440a18026022c54d8735152e145c39c8a6f06d601841ad809f8f022174392870304ae3984527408b8df6004c0458741013b023c544850f00c229bc04e8a4f147e170412683a114cd02761b1809d09ea076c3ef845714ad02761bf85311cc221ac3c682d10e3a486452b82f3023a299a047ca6f0a2e4364533808f00c2026c3bf87df10b6455472392fc8137115c6ce8a56811f436453382ad0512401c12d8ab507421702045c7171532145c1ad8745152e022c544826f0eb2436432e80af0d82299a045c35b0a1e4224030885b10ba219c050928114cd0216287806100261cd439c8a9714de43741b8924502aa0c5c51f840314cd01b6036802902361cf405f406d80da321c39d8c8880db1d0439f8cd08097071c637404994fa2fcc14d8c648067145c24e84f10a4a12dc14992a2804b03ac01281bf157100960128ba101d60714527804900662e52021c0ed02e64af4184832900860f5a024c34d01d634243c68781077a2ed486c8541179d00ce5278ba106e203ac02f8bcf00662f340ef873b00c22c4c024878d0f0244040a58bbd068e2ed2024c52f1a4e35540d580ed22fa2de2019ca4f1742145c14d85fd16f204dc5894025838e03aa005c4810a361c342ad40098ace3a02002c51b23d100060428049067e0cb400086091479000e05681bb038600940018537252e00140048155013a002c03d804b0066034a025cd09018500ce3c6878101522142005c1050222002c2df4009806600a2002c1bb00064a5c0258005015a0d8c0e1802500360d34004886310ca1d7c3b0839900da05540478f4503e6022a047d297015a0d8c08f80a503ca4a2c66e81d70b9241ac07f817705b604ec15883d308d101b6899809a801300240dd804b015a070c00d806d2022215432e86090eea035a036c0bd0232031c0864009800602b40e180cd00360ab41c6857d0d761af4036800881171d340ea406d86c6404442a865d0c120b7412085528097000c94b80ad06c606ec0e1801b020a022c07880d506f6002c3c6804b071a15f429786bd035605cc97c808f04d6402c80886c50211012e0e180ad00161e340dd81051a120442005c01b1cc2022a001c0ad06c60aec0dd81c3003601b400180f9020a022c05d80f10a2e0d6c298800b02223f1c351886b10de2c143c0885d0f22402c118400b86fe012a001c06d015a06ec066801b000602f405a81190cda0434004c2ad06c6006c00580da800706ec056806d02560d8c00180fd01720024083804b855a2534435922c800702b40368363019a000c058800902160ab406c800b814a0794945820f018900262458e610fc1000e03680ad00060d8c00582ad0096047c0048170809703341578303055a0ce466e928b20461edc2e4813b0c02012a005c94d10d61e3495a891d04f6002a001c0ad06c6040c04a81db023e000c03c406d8036046c03681bb025602dc03d80250a2e0d34056803302aa027c35681a301530304054409f815a0d8c012803302aa027c70a85170576045406e8609000e040c816827d027611a206ec5310dde0d34651855510b60a4c01d900503a203da06bc0e501ae038c06380de804b0094056c1c300fd009606e8483004a02a60bb8074804b03340b481630606009409f409f85623862047c08f014a0872019c065003637b41fc865d0c12048c03a87750065026e13f811680db070c01440658036046a030c061015a2b22030c06d015e3074054809f186e1cd461d90d9182e0184617806514be026c14d829d256a2f645c2863108462caa030c0610153019452f80af183a0dc40968c3b027a35546938d0901da305c0548bd90fda2caa09ec0af183a019452f878d0f023ab4615883700d904b6297806514be02bc60e806d0a6a04b43c687811d5a30ac09e851b0a9504f63c687811d5a30ac240806c825b019452f8df9106500160028db48037001400d412b800a46ba091c00509ed047e0028dd080d70014035411b800a331a08cc0051995045e0028caa82230014620410d800a315a085c00518b104260028c74820f00145684105800a2b7207ec00515e503e600289a681e3) (q (ReplayFast.packedGroup 6 0x3eea061cec5010a3afa060c549000502fe7bf93491fb102f62fd82770b7a18da05cc0b91d7602447db40bb802a3b2205cc015010a3b0205bc73123c901563268054816b17a405a800d013e00b205ac59b0b3e11c4002800281673b447ec80891f91009e013800e815f36f497e4083815e024476280831fa902c617d92c480c71fb411e862306ce06941dc401783ee005c0318274815b41e4001402b803e009c056823d006e00ac5b68b3721b22aaa057cecd011e3b12056c7b1168902a6730886a807301341e785190071028e7ef80851f9900561fb801481430fd400a409f88ea005204ec3b30029026e1fe8014812f135c00a4095899e0052048c3eb0029023e1f4801481170f8c00a408987c20052042c3dd0029020e200801481030fec00a40678a6e019a03fc3f11ec101f6290809680f7010c98d407783be000a03ac52d044501be1f7801480cb12147b4859480c7126413e405b8932016a02ec51b0005016e00b80028097220400140498a66000a021c51d000500462098011002900861d88015802a319400fc1c70005005600a8033072a012200ac033002a0a740074015975600dc5718003003e0e441f98371002a00843ef90051a12311c02f8c991936213c6124015806a0d8c6f880150f1a3dc464d4015806a342400a8c4680430084030401f803e3272010c0030eda1e6c64c805f188d007e016829d1756007c64d8b4d004200cc1ca806106c6079402482f10e41008601680370042311c571829b17e6111c5a6402d8066003a00fc00300660e5401b8043003e32540168ae2808700dc0218c990066000c53e8ae30cda0a6c6238bf30aae1f7c8ce8b4d07420182021c6e1000500ee005840e806f06fc0014033838a000a016c02d21b2311a016cc99006e05343ef802d006646746324033829a1dfc0198a4914ba29b451c840302aa09fa019c0f3228d00b65f98c99006e05343bf8035071200ec0198ead183200b45cd403385ce29240198a5c807732640a687df00764674536403b993205343bf814a806f4b94435927f193100ce6238389006a00b66f88014803f1c5c0df81c515c6007c00740299a0a46ec693402389d24d4a00dc3cd25c6006a00fc00d193a3ab43bf90051aaa2fcc5a6873b0a3a010c6848c46803719fc0684019841201740fb4013815611fc0f7400780c2007c668866b1975000e016800f0376006c03d801900c200a403a8013000e0a5c001401380ca004c061809501d61fbc1914019803600a400980c300ca01f4001c00301d5004e00d80190392006c009807e8037070c016800e803337240dd800f000e06f414d80288027008c00781c300520ab4009807b06e200cc00d8019016e14c490c891d13221c7c0b9869f241a09ec00340138046004a00dc023001e01944358867003500ce011800f0066019200cc023001e070c0148065055a06ec03d8371003212ec0b98d0500671e34802801b929a0c8c1b180ea8033008c00780650a2e06ec03d852f038600a41b8834f00360aec05f874d00321274149901100ea19747f981ed03a9007e33286671979005e28d841b006d004e0df81bb0025004600883fd07f60f8c7614011819e10041f58fce80070714001400d81a602240e2800f002e0184637800d002200cc627401181a6003c0068c6f00b6034c00b806116b20db40ef8caf0a2e0d34684852f02f61e349a1878110ba05549628725176a03040f2876b0e0a09a2006cc6f195a0044658801f00ee034c00b8061037e0e34573800d06e214bc0318cae803f004465880d3002e018418b8c4f16b20e34006829d05362ed400e8bf68023005c030834d0a5a1a840088317053a0a6c6278b59176a2fdc00f801c802f0aec00b804b01a5005e03080d3038a034c0078017037e2b9c1b88081195a2d6401d8ca522021dfc8028de51a4e2fdc07687ed010500ee3b880d300de00ea040c0d3037e2b9c1b8800f0ee6213c14d8cb1195e15bc5fb4017872a313c189801700ed010e10483892432010c48e403b853a2ed400e8b5880670a6c14e8bf7023a2ed200bc033002e313a019c0d3011206fc573803300c202049008ca4802f0224637803300c2034c01d8caf037e2b9c0e2800f0e76147402f8cb1010a3294880877f200a486414e8173002e2ed2042c0d300df1cec36d80828077034c0e3803300c2034c637803b00be313c0408085194900ee6378cb1006601841b9835507321f843ef90050dde27640698517012216cc18e81cd0076055c161806f0f5e06fc296800f0166093c2ff8ae71bf203ba019c089006631ba044c1c701a50216069859301ea32bc32e927d176a0a74044403381a6077c6578033001e0a7414d8bb517ee0d8c0df81db15cd0206637808101a60214044c1c5001d02061b6834d010246e2042c31300c22d640b686890ed6020e14e8bb4810340140698d0900b501de6278c6f195a034c0df80c715cd016e0df8ae6806707140694019838a1344064401186e63a52007c00f145a06fc009400f8026071c0088a6f001e2a6c00c8773152d0066009808915321cec0078a9b14de004400c810114cd00660448a99001e2a6c00880191512028c36d834706520c9c5278a850fe607043bf8a3f14ae4014169891a8033004c0448a990a3a003c54d801122021dfc8029219123a05cc076801700b628fa00bc0810caa) (ReplayFast.packedGroup 6 0x2bac00d8021086e001a022c63901de018400e876d15a500f657d811d15a602a4488403986e61c7c43592a51cc20182011c02d00062be40228cd30536302c01e8023001a00e42238b688047334c1ca80cf01a62da43a287df088e0d9c3118c5b19b21db4011403d807a00b2022c02d00060e54028803300060e54022804719a101160168003072a0114006879901c2191c5b486090846014a022c395019e013439180da8007007c0168c8715be0114006851500ae322c02f80e518862fac2978d0901621e345d0878103ea000a02bc02d15be1c5c1bf853100ae010c03b80bb00c202940a587ff0001011656f805d190e02f406780dd00da03ac645401b8176010c052801b0089001e212800680af00b46448c8b00ae2b7a02cc76f0059015e2bf8055805a03848a989ab19162b7c305860f0efe1e24298837f10ce219438f871d0ada4042003c02d1d5a1e2443287810fc22aac57d801d20222b4c32e876d000d014e01680331d5a1e043f0879900a22be462d823d00721db490f8ddb00c1013601686fb0e8a3e0c3cc404781d21e92022c0a500020644061403f818a00fa020c0bd022500d60448468800b066400240318c461892011c1e500c1005e80287df0f1a195c8748060802b2aac04c84230eb500465a082ed167d000e00183bc801f00cc045800e800b1bdc02d4003869a01a2000c003006a000400b8011008e089c0018001002e004400286df00e2011c11480308023000c05184c500a9000600180fd0066000c3c1801500ba000420c80b4800700cc00b80110326008c0678002802302f400b801f009a00448e2907d07a215ac2d4807b0dda00c404b84c9098e1e947ef905f230208245b440318022025404b84c726d63e540188f7e802f005c0418041098e0042020c011008a030c02b80591e723dfc02a80050dbe01047ee4045818602f48e2401180223d5405e80111eaa02240228f57011e3d4a022c0111eaa01142048a771ea202147a9404580223d540448eab01223d4a008c06f1ea2033c029806b00de3d4403f84710f66004406780d701ee0274881804480d711c40088f531eae04c40358f12808b3b940228f5a80ff01fc0408f5680ff033c03780531ea101be067807f08e201bc052800d00864964216808d1eb501fe0678f570066026c03f8ee5001e04840498f1280ff049c03f409b80663aac094800e80a711c402480b514ee167c0648eab00a63b94092802c81172f3c14e8c8a80e700cc2e0406986b63222023c40903c100d601a80a11f7500d60428100802f005c762808b1d95005e04d80911fa5000601a8069006e011c02e80d923d201cc363859b0002005a034c069017103f607f808101f903fe07f808b00de3ee2050c0a11fa904060478fc481ff3ef40428fce81fb023c0508fb681f3103420580ab23d500e61b88ead0c5e1dfc669920f18b5000e01c800281ef478c0014017802e000a01dc03b000503d60ff800280cb019400140238046000a078d0e50005006e00d80028017002c00140efa50e000a043c087000503ae2ae800281d315bc00140e5895a000a071c2cf0005037e1f6800281bb128c00140db84ea000a06cc40f0005035e174800280bf017c00140d58af6000a069c5570005034636b8002819f20dc00140cd8ab6000a064d10d000503163988002817f1cfc00140bd8902000a05dc73b000502de39a8002816b152c00140b384a218fa052c595000502762d28648811312140014015802a003a03dcfdd011e3fa2038cfdd010a3f2a034c09b011601bc75c40058bea001481f40559ea613247ef40458862003200ac09f0019001600f80150bd2015400285a10b3e166c2ce80691f923fc47c78045247a1e543f380711e4a117c0598fd91fda089c8fe8f9a80e302cc7ec82271f36170c5884069800a17a42cf80c300e202742f38005002a17a42d08227018a01ec034934908821e543f38201043e0b9c6a98fde80f702147bf4071813a01540028015000612042f4859b0b420034219807b0f2a1f9c41f807108be022411381391dea02f478640898bd200142cf80c280f702fc9a480891e363bbc09c8eae80e300142f485e71e42022475382271e3a01c410f807b1e55027600a80050b3e16747e585a11ee60b1c02a85e70006018424481d7001e1b64028407b8ace15ac8af9160802b17a402a80050b42167c2cd8fa51f623db49a48795107e01ec11380151d6d01ee7c880bd1f66117c0644055800a02d47d685e70b3a02d400280030b3e3f0c7f2935509421b6465d40058006152402a80030b3a166c05a859f0bd2179c00280b9014a003a003c77500c1001603d8739000a02dc0038519097212cc04b816b09621e8a003c00d013a00847df8775000d02760068c7719760d3414d8ead17fa1e0400e87e1025e314203dc115000a02dc03d800d01ce032c7818f051dfa1284410407b8972064c05c4055816a16842cf859b0b3a17a42f3800301760334030807b0e8a0d7416e82ad0bee15240018f75000a3ea47d18fab001a008404e86cd00a9033600185e9016a16842cf859d019a15247ba8fa903261f0a066c0030a923e8c00a8eb28177000c2cd859d0bce02ec030807b0ea102ee2f4859d0b3e168405a80030a923dd416382c51f7e3cec0c980ba81933e9c7c88f6d08823c7a062c0851f29030e0618091002a))) (q (ReplayFast.packedGroup 5 0x19bc0cf879102aa34140b98019006a19142e685cb061e2f6a00cc05b06ce0064248849521ae1ef489f86cf028a037c213842b09523f0200cc05b017e01f407a8bd3060a1cca009c00319160dfc8a3807501da105c07840018002004c02180c5014a004c00080c50031007601e921e8027000400983711a4e03b490f8003002634241ca801d0a2e0dac02b8051074e0182018c0890a5e349407680f680274014016400180b60e540098745005a40140189219123a05cc0768065000100c602d839500261d1401880a509da01ac07680648063016c1ca802d200a1d141b8800102e63412016c77f008a0032009c0030de6004c18b8319001a01143bf806110ce49fc02c807918bd004e1b8804700190046067801f0006025c02d8003005a1d140098011000e031c2688b5d17fa00fc628401380ce4c243e7401180222d1c009800309a231ea008c0030a5e02f421280d5033a13448028011009234245f38bb3187d00b620d8031018a017c06c80ed00b600b4034806b800614bc00380af0632031c62f806100f2303a034c00309a231f202fc003228e03b406c405b8d96000a02bcbdf000e310a001c037000500ce00680fb174100b637a86f30e89005600a802c804f00cc013403b806600ea029c0e10059002e019800a80a31ec4016404d8eb600b2024cdf90059011e317802c808b3ab4016403d8066376a01ccea3005900ae8a9802c805337940164025877a00b2011c29d00590086079802c8037032c01640178066039a003c29b0059000e0018023000e005c06080bd011200660008173005a00341b88d050f1a1e047564017805a001c00b80b700be0394067800d1d5a0a6c3bf87ef17bd005e0248087000e006400b801b001a2db40758b6a80372db4016802b1b3a156200cc007003a006c00c8059005a0034298829b0072255405380e10d4a1e24305860f0b722194280864d202100763b4802c803703ac02c4017809200b404380070036005c00e80eb053a2f3a00ec02d053a2f3200bc049010e001c00b8cd5088e436462e40178036001c0758371002e34240148c5e803701240168087000e0dc40068019047a007400d802118be18bc07083130c12157c03040218092021c00e800d005a14c4289823d04da3ab406580e1002e04d435280390bfa1dfc304860b0c1e0c1c4c585b909be083428083270c9602ca00dc02d19aa210c62e4019805a0a740124007809200b400380bd010e2bec02e80dd15fa2aac071829d0fc22ae414d8ac1007a01843b6850f15a62bac0b780190fd9001e555800701120622003c02d001a0a6c5608ead0f021f843c2880515560264065809f008a) (q (ReplayFast.packedGroup 4 0x1f84432800b15a6001c5608aab0c8e03a421182548017122c0014009800600040048001003e2b7c0058003001e18c400887df10ce00ba008c0030002122c00a8ad2801f000c000800f0022008c005919d0e3621ac3c08aab157201840f2848b069a0094054804d15a6003457d8b7500c5003e007801186e6002a007c0010fbe219c38d8afc8017000457e40098d422bf2002c4d115d5000600c80010012001400f801701120344005800f000600e48a34005803e0014005c0ab004d001603980cf001200ec3838617011203443e480d9000603b4087914716da178c00281f707863c8c0568221009e002c104822a8017069c0c581948013016c00f8011002e033c3a280090016012c32380728013004402d8089222a002407c4011803e2b8400880cd00360034012877f200a033400f80310025006e001805b0e8a14bc00980c7005a40140118073004e05fc5ca4013801a322401980528023016c313862b00ba033c02087448003004400f80130002069c0068c8900561dfc3c4900510ca006c0148bea8037000c644800d04da015402990270c12018411e801c8027004c00cc0970005004e02180010112034405280bf001a322c0018043014a02fc04480d1002631dc297801b0a2a1bc41bf814d0d4243648a3927f0efe03b4010886b10de) (ReplayFast.packedGroup 1 0x6e000400f8adf000600040048007017a00640688afb033a0012003c0010012003402287810f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37201 : (runProg 6 (evenMask 217) (s37201,get4 s37201 0) p37201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),(R (R Z4694 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1838 44),Z5571,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),(R Z6494 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,Z3996,Z141,Z141⟩,⟨Z1164,Z4866,Z1164,Z1164⟩,⟨(R u103 Z2058 103),Z5744,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2984,Z6674,Z2984,Z2984⟩⟩,⟨⟨Z334,(R Z4278 u20 20),Z334,Z334⟩,⟨Z1401,Z5311,Z1401,Z1401⟩,⟨(R u109 Z2326 109),Z6010,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R (R Z7008 u64 64) u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4478,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z7540,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z4728,Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5608,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,(R Z6534 u99 99),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z182 76),Z4032,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4903,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u44 Z2150 44),Z5787,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u43 Z3005 43),(R Z6712 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u24 Z363 24),Z4335,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1469 29),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6048,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R (R Z7144 u64 64) u99 99),Z3237,Z3237⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4519,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5460 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7631 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z4796 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,Z5658,Z1961,Z1961⟩,⟨(R u103 Z2830 103),(R Z6572 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1316,(R (R Z5231 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u44 (R u43 Z2192 43) 44),Z5850,(R u44 (R u43 Z2192 43) 44),(R u44 (R u43 Z2192 43) 44)⟩,⟨Z3047,(R Z6848 u99 99),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z408 1),Z4371,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R Z5366 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),Z6102,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3309,Z7307,Z3309,Z3309⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4574 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1750,Z5492,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6370,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7746,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z4837,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2019 103),Z5705,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2953,Z6610,Z2953,Z2953⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4239 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1357 u92 92),Z5267,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2299 45),Z5966,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3083,Z6924,Z3083,Z3083⟩⟩,⟨⟨(R Z483 u12 12),Z4418,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1530 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),(R Z6166 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3339,(R Z7492 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z906 u20 20),Z4612,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1822,Z5529,Z1822,Z1822⟩,⟨Z2663,Z6410,Z2663,Z2663⟩,⟨Z3615,Z7810,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,Z4702,Z967,Z967⟩,⟨Z1863,Z5580,Z1863,Z1863⟩,⟨Z2734,(R Z6504 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4006,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,(R (R Z4885 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2065 103),(R (R Z5748 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2988,Z6682,Z2988,Z2988⟩⟩,⟨⟨(R u103 Z342 103),(R Z4302 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1407 u92 92),(R Z5315 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2332 45),Z6018,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,Z7029,Z3198,Z3198⟩⟩,⟨⟨Z555,Z4496,Z555,Z555⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7544,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z4774,Z1031,Z1031⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R Z2783 u120 120),Z6546,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z186,(R (R Z4036 u56 56) u120 120),Z186,Z186⟩,⟨(R u29 Z1266 29),(R Z5203 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2170,Z5808,Z2170,Z2170⟩,⟨Z3012,(R Z6763 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u24 Z372 24),Z4350,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1485 93),(R Z5347 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6064,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,(R Z7169 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4536,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5466,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6284,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7709 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),Z4803,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1965,Z5669,Z1965,Z1965⟩,⟨(R Z2835 u120 120),(R Z6584 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4210,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,(R (R Z5243 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u44 (R u43 Z2199 43) 44),(R (R Z5865 u56 56) u120 120),(R u44 (R u43 Z2199 43) 44),(R u44 (R u43 Z2199 43) 44)⟩,⟨(R Z3051 u107 107),Z6860,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5373 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2481 80),(R Z6126 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3314 u120 120),Z7314,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4584,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R Z7762 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z4846,Z1146,Z1146⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5715,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2964,Z6618,Z2964,Z2964⟩⟩,⟨⟨(R Z298 u78 78),Z4247,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1362,Z5282,Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6951,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z499 76),Z4435,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1552 u78 78),(R (R (R Z5412 u20 20) u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R Z7514 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨(R u44 Z1826 44),Z5537,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,Z6418,Z2670,Z2670⟩,⟨Z3620,(R Z7841 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4711 u56 56) u120 120),Z971,Z971⟩,⟨(R (R Z1868 u99 99) u108 108),Z5586,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2752,(R Z6518 u92 92),Z2752,Z2752⟩⟩,⟨⟨Z173,Z4012,Z173,Z173⟩,⟨(R Z1198 u88 88),(R (R Z4894 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z2992,(R Z6688 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z346 103),Z4316,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1411 u92 92),(R Z5320 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6026 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3207,Z7054,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4500 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1594 93),Z5447,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7587 u64 64) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨(R Z1039 u92 92),Z4782,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1940,(R (R Z5643 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2787,Z6554,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5207 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5813 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3026,(R Z6817 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4356 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1489 93),(R Z5353 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6078,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,Z7207,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4540 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3525,(R (R Z7726 u64 64) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),Z4810,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1971,(R (R Z5689 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R Z6592 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z270,Z4219,Z270,Z270⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u44 (R u43 Z2245 43) 44),(R (R Z5869 u56 56) u120 120),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3061,(R Z6877 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z452 65),Z4401,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1505 29),(R Z5380 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z6136 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R Z7361 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4595,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5506,Z1761,Z1761⟩,⟨Z2628,Z6390,Z2628,Z2628⟩,⟨Z3586,(R Z7771 u99 99),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1151 24),Z4856,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2030,Z5722,Z2030,Z2030⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨Z305,(R Z4254 u20 20),Z305,Z305⟩,⟨Z1369,(R (R Z5303 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6963,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4453 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1556 29),(R Z5416 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z6192 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,Z7523,Z3373,Z3373⟩⟩,⟨⟨Z926,(R (R Z4660 u56 56) u120 120),Z926,Z926⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨(R Z2677 u120 120),Z6430,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3637,(R Z7847 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R (R Z4716 u56 56) u120 120),Z981,Z981⟩,⟨(R Z1894 u39 39),Z5598,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2769,(R Z6526 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z178 76),Z4022,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1204 24),(R (R Z4899 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2128 109),(R (R Z5783 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2996,(R Z6698 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u24 Z356 24),Z4326,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1426,(R Z5326 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2356 109),Z6034,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),Z7087,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4508,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5452,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6258 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7625,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z4789 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R (R Z5648 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2813 u39 39),Z6564,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z5218 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2186 u108 108),(R (R Z5843 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3034,(R Z6839 u99 99),Z3034,Z3034⟩⟩,⟨⟨Z392,Z4364,Z392,Z392⟩,⟨(R u93 Z1493 93),(R Z5360 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6086,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3300,(R (R Z7264 u64 64) u99 99),Z3300,Z3300⟩⟩,⟨⟨Z776,Z4553,Z776,Z776⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3550,(R Z7735 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z4823,Z1114,Z1114⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R (R Z6599 u64 64) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z285,Z4234,Z285,Z285⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R u44 Z2253 44),Z5954,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3068 44),(R Z6906 u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4407 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1509 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6150,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3323,Z7390,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4605 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R (R Z5517 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2652 u20 20),Z6396,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3595,(R (R Z7790 u64 64) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3988 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1157 24),Z4861,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2048,Z5735,Z2048,Z2048⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨Z329,(R Z4266 u20 20),Z329,Z329⟩,⟨Z1381,(R (R Z5307 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z5998,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u43 Z530 43),Z4466,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1566 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z6200 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3405,(R Z7534 u99 99),Z3405,Z3405⟩⟩,⟨⟨Z932,Z4670,Z932,Z932⟩,⟨Z1834,Z5556,Z1834,Z1834⟩,⟨Z2681,Z6442,Z2681,Z2681⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z958 u20 20),(R (R Z4695 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1856,(R (R Z5577 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z6496 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3998,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1165,Z4867,Z1165,Z1165⟩,⟨(R u103 Z2060 103),Z5745,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2985,Z6676,Z2985,Z2985⟩⟩,⟨⟨(R u103 Z336 103),(R Z4285 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1402,Z5312,Z1402,Z1402⟩,⟨(R u109 Z2328 109),Z6012,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z7011,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4479,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6218,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z7541,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z4730,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5612,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,(R Z6536 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z183,(R (R Z4033 u56 56) u120 120),Z183,Z183⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5196 u20 20),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u44 Z2151 44),Z5797,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3006,Z6723,Z3006,Z3006⟩⟩,⟨⟨(R u24 Z365 24),Z4336,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1472 29),(R Z5341 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2363 109),Z6050,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z7165,Z3242,Z3242⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4526,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5461,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6276,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7689 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z4798 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R (R Z5659 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2831,(R Z6578 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z249 14),Z4202,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1317,Z5233,Z1317,Z1317⟩,⟨(R u44 (R u43 Z2193 43) 44),Z5851,(R u44 (R u43 Z2193 43) 44),(R u44 (R u43 Z2193 43) 44)⟩,⟨(R Z3048 u107 107),(R Z6850 u99 99),(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4374,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1498 93),(R Z5368 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),Z6106,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3311 u120 120),Z7310,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4575 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1751,Z5493,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z6372,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3569,(R Z7747 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z4838,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z5710,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2958,Z6612,Z2958,Z2958⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4240 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,(R (R Z5273 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z5974,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3089,Z6927,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z488 76),Z4422,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1531 93),(R Z5409 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2504 49),Z6170,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩,⟨⟨(R Z907 u20 20),Z4615,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1823 44),Z5530,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2664,Z6412,Z2664,Z2664⟩,⟨Z3616,(R Z7811 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,Z4704,Z968,Z968⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5581 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2742,(R Z6512 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4009,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1195 u88 88),Z4886,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2067,(R (R Z5749 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2989,Z6683,Z2989,Z2989⟩⟩,⟨⟨Z343,(R Z4306 u20 20),Z343,Z343⟩,⟨(R Z1408 u92 92),(R Z5316 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6020,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3201,(R Z7030 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4497 u56 56) u120 120),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1591 93),Z5442,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6230 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z7545 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4777,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1930,(R (R Z5621 u56 56) u120 120),Z1930,Z1930⟩,⟨(R Z2784 u120 120),Z6548,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4038,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1278,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1278,Z1278⟩,⟨Z2171,Z5809,Z2171,Z2171⟩,⟨(R u43 Z3016 43),(R Z6778 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z380,Z4351,Z380,Z380⟩,⟨(R u93 Z1486 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6066 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,(R Z7172 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4537 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5469 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6286,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7710 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1098 24),Z4804,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1966,Z5671,Z1966,Z1966⟩,⟨Z2893,(R Z6586 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z262 14),Z4214,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨(R u43 Z2209 43),Z5866,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3052,(R Z6862 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z441 65),Z4387,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z5375 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u108 108),(R Z6128 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3315 u120 120),Z7318,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4587,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1758,(R (R Z5503 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3581,(R Z7767 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z4847,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2027 103),Z5716,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨(R Z299 u78 78),Z4248,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1363,(R (R Z5294 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u109 Z2315 109),(R Z5986 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6954,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4449,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1553,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3355,(R Z7520 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z923,(R (R Z4657 u56 56) u120 120),Z923,Z923⟩,⟨(R u44 Z1827 44),(R (R Z5538 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2674,Z6420,Z2674,Z2674⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R (R Z4712 u56 56) u120 120),Z972,Z972⟩,⟨(R (R Z1869 u99 99) u108 108),Z5588,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2754,(R Z6520 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z174,Z4014,Z174,Z174⟩,⟨(R Z1199 u88 88),Z4895,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z5754,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2993,Z6690,Z2993,Z2993⟩⟩,⟨⟨Z347,Z4318,Z347,Z347⟩,⟨Z1414,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2337 45),(R Z6027 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,(R Z7067 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4504,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1595 93),Z5449,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z6244,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R Z7596 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4784 u20 20),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,Z5644,Z1943,Z1943⟩,⟨Z2802,Z6558,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1292 93),Z5208,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5814,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,(R Z6831 u92 92),Z3029,Z3029⟩⟩,⟨⟨Z386,Z4357,Z386,Z386⟩,⟨(R u93 Z1490 93),(R Z5356 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6080,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3294,(R Z7238 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u80 Z757 80),Z4547,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1725,Z5476,Z1725,Z1725⟩,⟨(R u49 Z2577 49),Z6352,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3545,(R (R Z7729 u64 64) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),Z4811,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1972,(R (R Z5698 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2928 113),(R Z6594 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z276,Z4220,Z276,Z276⟩,⟨Z1342,(R (R Z5254 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u44 (R u43 Z2247 43) 44),(R (R Z5870 u56 56) u120 120),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨(R u44 Z3062 44),(R Z6882 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5381 u20 20),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2493 49),Z6138,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3319,(R (R Z7369 u64 64) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5510,Z1762,Z1762⟩,⟨(R Z2649 u56 56),Z6391,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3589,(R (R Z7775 u64 64) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1152 24),Z4857,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨Z308,(R Z4256 u20 20),Z308,Z308⟩,⟨Z1370,Z5304,Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6966,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z512,(R (R Z4454 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1557 29),(R Z5417 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R Z7530 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z927,Z4663,Z927,Z927⟩,⟨Z1831,(R (R Z5547 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2678,Z6432,Z2678,Z2678⟩,⟨Z3639,(R Z7848 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R (R Z4718 u56 56) u120 120),Z984,Z984⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5603,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z6528 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z179,Z4023,Z179,Z179⟩,⟨(R u24 Z1209 24),(R (R Z4900 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2133 u107 107),(R (R Z5784 u56 56) u120 120),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2997,Z6702,Z2997,Z2997⟩⟩,⟨⟨Z357,Z4330,Z357,Z357⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5328 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2357 109),Z6035,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3233 u64 64),(R Z7094 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),Z5454,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R Z6260 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R Z7626 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R Z4790 u20 20),Z1065,Z1065⟩,⟨Z1951,(R (R Z5649 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u103 Z2827 103),(R Z6566 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4190 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5219,Z1307,Z1307⟩,⟨Z2187,(R (R Z5847 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3038,Z6840,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z394 80),Z4366,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1494 93),(R Z5361 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6090,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3302,Z7269,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4556,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6364,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3559,(R (R Z7740 u64 64) u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨Z1128,Z4824,Z1128,Z1128⟩,⟨Z1976,(R (R Z5702 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2942,(R (R Z6600 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z286,Z4236,Z286,Z286⟩,⟨(R Z1354 u92 92),Z5259,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2254 44),Z5956,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3072 44),Z6909,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4408 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5388 u20 20),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2498 49),Z6154,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3325,(R Z7391 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z883,(R (R Z4606 u56 56) u120 120),Z883,Z883⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6398 u64 64),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3596,(R (R Z7793 u64 64) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),Z4863,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5736,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨(R u103 Z330 103),(R Z4270 u20 20),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1382,(R (R Z5308 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6000,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R (R Z6991 u64 64) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z531 43),Z4468,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1567 29),Z5429,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,(R Z7536 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z933,Z4671,Z933,Z933⟩,⟨(R u44 Z1835 44),Z5557,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z6444,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z959 u20 20),(R (R Z4696 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1857,Z5578,Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R (R Z6498 u92 92) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3999,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1186,(R (R Z4872 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u103 Z2061 103),Z5746,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2986,Z6678,Z2986,Z2986⟩⟩,⟨⟨Z340,(R (R (R Z4298 u20 20) u56 56) u120 120),Z340,Z340⟩,⟨Z1404,(R Z5313 u20 20),Z1404,Z1404⟩,⟨Z2329,Z6014,Z2329,Z2329⟩,⟨Z3183,Z7013,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z546 76),Z4486,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1582 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6222,Z2522,Z2522⟩,⟨Z3455,Z7542,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z4732,Z1019,Z1019⟩,⟨Z1924,(R (R Z5613 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6538,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4034 u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1254,(R Z5198 u20 20),Z1254,Z1254⟩,⟨(R u44 Z2152 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u43 Z3009 43),(R Z6730 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z366,Z4342,Z366,Z366⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5342 u20 20),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,(R Z6058 u92 92),Z2382,Z2382⟩,⟨Z3258,(R Z7166 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4527,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6278,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R (R Z7696 u64 64) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4799,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5660,Z1963,Z1963⟩,⟨(R u103 Z2832 103),(R Z6580 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u14 Z255 14),Z4203,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1321,Z5234,Z1321,Z1321⟩,⟨(R u44 (R u43 Z2197 43) 44),(R (R Z5863 u56 56) u120 120),(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨(R Z3049 u107 107),(R (R Z6855 u64 64) u99 99),(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨(R Z429 u13 13),Z4378,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1499 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2476 80),Z6114,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3312 u120 120),(R Z7311 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4576 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1753,(R (R Z5499 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,(R Z7758 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z4839,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5713 u56 56) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2959,Z6614,Z2959,Z2959⟩⟩,⟨⟨Z296,Z4243,Z296,Z296⟩,⟨(R Z1359 u92 92),Z5280,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5976,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3099 u108 108),(R Z6931 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z489 76),Z4430,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1533 93),(R Z5410 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z7500 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z920,Z4616,Z920,Z920⟩,⟨Z1824,Z5531,Z1824,Z1824⟩,⟨Z2668,(R Z6414 u99 99),Z2668,Z2668⟩,⟨Z3618,(R Z7816 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z4706,Z969,Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5582 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2743,(R Z6514 u92 92),Z2743,Z2743⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4010,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),Z4887,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2069,Z5750,Z2069,Z2069⟩,⟨Z2990,Z6684,Z2990,Z2990⟩⟩,⟨⟨(R u103 Z344 103),(R Z4310 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1409 u92 92),(R Z5317 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2334 45),Z6022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R Z7033 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4498 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1592 93),Z5444,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7559,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4780 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1936,Z5633,Z1936,Z1936⟩,⟨Z2785,Z6550,Z2785,Z2785⟩⟩,⟨⟨Z190,Z4039,Z190,Z190⟩,⟨(R u93 Z1281 93),(R Z5205 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R (R Z5811 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3017,Z6798,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z381 80),Z4352,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1487 93),(R Z5350 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6068 u99 99),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3263,Z7174,Z3263,Z3263⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4538 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5470,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6288,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R (R Z7711 u64 64) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),Z4806,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z6588 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z265 14),Z4215,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨(R u44 (R u43 Z2243 43) 44),Z5867,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨(R u44 Z3055 44),(R Z6873 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4388,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),Z6130,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3316 u120 120),(R Z7319 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R (R Z5504 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,(R Z7768 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z4849,Z1148,Z1148⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5720,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2969,Z6624,Z2969,Z2969⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨Z1365,Z5295,Z1365,Z1365⟩,⟨(R u109 Z2316 109),(R Z5987 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6957,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z501 76),Z4450,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1554 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R (R Z7521 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z924,(R (R Z4658 u56 56) u120 120),Z924,Z924⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨(R Z2675 u120 120),Z6426,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3633,(R Z7845 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z4714 u56 56) u120 120),Z979,Z979⟩,⟨(R Z1870 u108 108),Z5593,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2757 u56 56),(R Z6522 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z175 76),Z4015,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1200,Z4896,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,Z6694,Z2994,Z2994⟩⟩,⟨⟨Z353,Z4319,Z353,Z353⟩,⟨Z1417,(R Z5324 u20 20),Z1417,Z1417⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6028 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3209,Z7082,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4506,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,(R (R Z5450 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6252 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R Z7604 u64 64) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4785 u20 20),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1946,Z5645,Z1946,Z1946⟩,⟨Z2805,Z6560,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z206 1),Z4046,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z5815,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3030,(R Z6835 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z388 80),Z4358,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1491 93),(R Z5358 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3296,(R Z7240 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z758 80),Z4550,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1733,(R (R Z5477 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2578 49),(R Z6358 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R (R Z7731 u64 64) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1110 24),Z4819,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1973,Z5699,Z1973,Z1973⟩,⟨(R u113 Z2933 113),(R Z6596 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z277,Z4226,Z277,Z277⟩,⟨Z1343,Z5255,Z1343,Z1343⟩,⟨(R u44 (R u43 Z2248 43) 44),(R (R Z5871 u56 56) u120 120),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨(R u44 Z3066 44),(R Z6883 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z459,(R (R Z4405 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z5383 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),Z6146,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3320,(R Z7376 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z5514,Z1763,Z1763⟩,⟨(R (R Z2650 u20 20) u56 56),Z6392,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3591,(R (R Z7786 u64 64) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1154 24),Z4858,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2043,Z5733,Z2043,Z2043⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨(R Z322 u39 39),(R Z4258 u20 20),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R Z5994 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6970 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z524,Z4462,Z524,Z524⟩,⟨(R u29 Z1564 29),Z5418,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6196,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R Z7531 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z928,Z4664,Z928,Z928⟩,⟨(R u44 Z1832 44),Z5549,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2679 u120 120),Z6434,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3641,Z7849,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4719 u56 56) u120 120),Z985,Z985⟩,⟨(R u109 Z1905 109),(R (R Z5604 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R Z6530 u64 64) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z180,Z4024,Z180,Z180⟩,⟨(R u24 Z1215 24),Z4901,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2136,(R (R Z5785 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2998,Z6704,Z2998,Z2998⟩⟩,⟨⟨(R u24 Z359 24),Z4332,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5330 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2358 109),Z6038,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),(R Z7106 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4512,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1648 80),Z5457,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2550 113),Z6270,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7629 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z4792 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,Z5654,Z1953,Z1953⟩,⟨Z2828,(R Z6568 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨(R Z2188 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3043,Z6842,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z397 80),Z4368,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1495 93),(R Z5362 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3303,Z7285,Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4564,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1737,(R (R Z5490 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6366 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3560,Z7742,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1138,Z4828,Z1138,Z1138⟩,⟨(R u103 Z2011 103),(R (R Z5703 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩,⟨⟨Z289,(R (R Z4237 u56 56) u120 120),Z289,Z289⟩,⟨(R Z1355 u92 92),Z5263,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2259 44),Z5958,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3079,Z6912,Z3079,Z3079⟩⟩,⟨⟨(R u14 Z477 14),Z4410,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1527 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z6156,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z7396 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4607 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u44 Z1820 44),Z5525,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6400 u64 64),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3613,(R (R Z7795 u64 64) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R Z4864 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R Z2055 u39 39) u56 56),Z5737,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2982,Z6668,Z2982,Z2982⟩⟩,⟨⟨Z332,(R Z4274 u20 20),Z332,Z332⟩,⟨Z1383,(R (R Z5309 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6006,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),Z6993,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4470,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6212,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,(R Z7537 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨(R u44 Z1836 44),(R (R Z5568 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2687 49),(R Z6446 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z4700,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨Z2731,(R (R Z6500 u92 92) u99 99),Z2731,Z2731⟩⟩,⟨⟨(R Z164 u20 20),Z4002,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1187,Z4873,Z1187,Z1187⟩,⟨(R u103 Z2063 103),(R (R Z5747 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2987,Z6680,Z2987,Z2987⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1406,(R Z5314 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R Z7015 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨(R u93 Z1583 93),Z5440,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z7543,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4773,Z1025,Z1025⟩,⟨Z1927,Z5614,Z1927,Z1927⟩,⟨(R Z2782 u120 120),Z6540,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4035 u56 56) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1255 29),(R Z5201 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z5807 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u43 Z3011 43),(R Z6747 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u24 Z369 24),Z4349,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1484 93),(R Z5345 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6062,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3259,Z7168,Z3259,Z3259⟩⟩,⟨⟨Z724,Z4533,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨Z1964,(R (R Z5668 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u103 Z2833 103),(R Z6582 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u14 Z256 14),Z4206,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨(R u44 (R u43 Z2198 43) 44),(R (R Z5864 u56 56) u120 120),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨(R Z3050 u107 107),Z6857,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R Z5371 u20 20),Z1500,Z1500⟩,⟨(R u80 Z2477 80),Z6118,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3313,Z7312,Z3313,Z3313⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4583,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1755,Z5500,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R Z4845 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5714,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2962,Z6616,Z2962,Z2962⟩⟩,⟨⟨(R Z297 u78 78),Z4246,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,(R (R Z5281 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6950 u99 99),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z495,Z4432,Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z5411 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R (R Z7513 u92 92) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z921,Z4618,Z921,Z921⟩,⟨Z1825,Z5535,Z1825,Z1825⟩,⟨Z2669,(R Z6416 u99 99),Z2669,Z2669⟩,⟨Z3619,Z7835,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R (R Z4710 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1867 u99 99),(R (R Z5583 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2751,(R Z6516 u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u76 Z172 76),Z4011,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1197 u88 88),Z4888,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2082 u120 120),Z5751,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2991,(R Z6686 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u103 Z345 103),Z4314,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1410 u92 92),(R Z5318 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2335 45),Z6024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,(R Z7035 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4499 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1593 93),Z5445,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6240,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7560 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z4781,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1937,(R (R Z5634 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2786 u120 120),Z6552,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z194,Z4042,Z194,Z194⟩,⟨(R u93 Z1286 93),(R Z5206 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z5812 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u43 Z3018 43),(R Z6805 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z383,(R (R Z4354 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1488 93),(R Z5351 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6070,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3291,(R Z7206 u99 99),Z3291,Z3291⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4539 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨Z2575,(R Z6292 u64 64),Z2575,Z2575⟩,⟨Z3524,(R Z7725 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z4809 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1969,(R (R Z5676 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z6590 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4216,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1330,Z5251,Z1330,Z1330⟩,⟨(R u44 (R u43 Z2244 43) 44),Z5868,(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨(R u44 Z3060 44),Z6876,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4394,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R Z5379 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),(R Z6134 u99 99),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,(R (R Z7352 u64 64) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4594,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,(R (R Z5505 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z6388,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3585,(R Z7770 u99 99),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1149 24),(R (R Z4855 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5721 u56 56) u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2970,Z6654,Z2970,Z2970⟩⟩,⟨⟨Z302,Z4252,Z302,Z302⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R Z5988 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6958 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨(R u29 Z1555 29),(R Z5415 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R Z6190 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R Z7522 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z925,(R (R Z4659 u56 56) u120 120),Z925,Z925⟩,⟨(R u44 Z1829 44),Z5541,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2676 u120 120),Z6428,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R (R Z4715 u56 56) u120 120),Z980,Z980⟩,⟨Z1871,(R (R Z5594 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2768,(R Z6524 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z176 76),Z4016,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1203 24),(R (R Z4898 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2995,Z6696,Z2995,Z2995⟩⟩,⟨⟨Z354,Z4322,Z354,Z354⟩,⟨Z1420,(R Z5325 u20 20),Z1420,Z1420⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6030,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3211,(R Z7086 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4507,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1617 24),Z5451,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R Z7611 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z4787 u20 20),Z1042,Z1042⟩,⟨Z1947,(R (R Z5647 u56 56) u120 120),Z1947,Z1947⟩,⟨(R (R Z2810 u39 39) u56 56),Z6562,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2185 u108 108),Z5816,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3032,(R (R Z6838 u64 64) u92 92),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z390 80),Z4362,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6084,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3297,(R (R Z7247 u64 64) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z759 80),Z4551,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6360 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,(R Z7733 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),(R (R Z4822 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R u113 Z2934 113),(R (R Z6598 u64 64) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z283,Z4227,Z283,Z283⟩,⟨Z1351,Z5257,Z1351,Z1351⟩,⟨(R u44 (R u43 Z2250 43) 44),Z5872,(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3067,Z6903,Z3067,Z3067⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4406 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5385 u20 20),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2496 49),Z6148,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3321,(R Z7387 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z5516,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6394,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3593,(R Z7789 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1155 24),Z4859,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2045,(R (R Z5734 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2976,Z6662,Z2976,Z2976⟩⟩,⟨⟨(R Z323 u39 39),(R Z4262 u20 20),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,Z5306,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R Z5996 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6984 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u43 Z525 43),Z4463,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1565 29),Z5422,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6198 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,(R Z7533 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z931,Z4667,Z931,Z931⟩,⟨(R u44 Z1833 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2680 u120 120),Z6440,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4720 u56 56) u120 120),Z986,Z986⟩,⟨(R u109 Z1906 109),Z5605,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z6532 u64 64) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z181 76),Z4030,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4902,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u44 Z2149 44),Z5786,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z360,Z4334,Z360,Z360⟩,⟨(R u29 Z1468 29),(R Z5335 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6046,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4516,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5459,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7630,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R Z6570 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z244,Z4196,Z244,Z244⟩,⟨Z1311,Z5230,Z1311,Z1311⟩,⟨(R u44 (R u43 Z2191 43) 44),(R (R Z5849 u56 56) u120 120),(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R Z3046 u107 107),(R Z6847 u64 64),(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨(R Z402 u88 88),Z4370,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1496 93),(R Z5364 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6098 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3306,(R Z7291 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4573 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1749,Z5491,Z1749,Z1749⟩,⟨(R u49 Z2589 49),(R Z6368 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,Z7745,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z4834 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u103 Z2013 103),(R (R Z5704 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2952,Z6608,Z2952,Z2952⟩⟩,⟨⟨Z292,(R (R Z4238 u56 56) u120 120),Z292,Z292⟩,⟨(R Z1356 u92 92),(R (R Z5264 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2297 45),Z5962,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,Z6918,Z3080,Z3080⟩⟩,⟨⟨(R u14 Z478 14),Z4414,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1528 93),(R Z5401 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),Z6158,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3337,(R Z7490 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4608 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1821,(R (R Z5528 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2662,(R Z6408 u92 92),Z2662,Z2662⟩,⟨Z3614,(R (R Z7796 u64 64) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3994,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1161,Z4865,Z1161,Z1161⟩,⟨(R u103 Z2057 103),(R (R Z5743 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2983,(R Z6672 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u103 Z333 103),(R Z4276 u20 20),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1386,Z5310,Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6008,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R Z7000 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4476,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6214,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R (R Z7538 u64 64) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z936,(R (R Z4693 u56 56) u120 120),Z936,Z936⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z6448 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37201 ok37201)
