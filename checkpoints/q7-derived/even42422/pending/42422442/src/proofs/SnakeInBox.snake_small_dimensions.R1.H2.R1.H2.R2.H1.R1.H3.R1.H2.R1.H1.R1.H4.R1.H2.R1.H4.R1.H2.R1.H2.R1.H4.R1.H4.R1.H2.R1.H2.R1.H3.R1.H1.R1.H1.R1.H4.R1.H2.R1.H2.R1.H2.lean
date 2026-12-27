import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s38438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1941725) (lf 57349) (lf 57349)) (node (lf 12886196380) (lf 86866653634590) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 117661971955796) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 134148673929284) (lf 14832738461) (lf 14832738461))) (node (node (lf 92918464454791) (lf 3195173) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 1117009268907638868) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485861384) (lf 1144001175227056158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986864231) (lf 9002983960264349253640) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789794823) (lf 3473755) (lf 43432789794823) (lf 43432789794823)) (node (lf 1482805) (lf 7379562399781945344016) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 819754093462863924) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654017663206) (lf 9002947946860493013028) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 810733704834072708) (lf 107212048023568) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1107970729880502284) (lf 119311441649815) (lf 119311441649815)) (lf 113039213253971785714155574))) (node (node (node (lf 1597575) (lf 17047683264) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 954857684640227372) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 756690505747988508) (lf 680003) (lf 680003)) (node (lf 139652943757470) (lf 1098992668690514000) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 5033287691) (lf 3178809) (lf 5033287691) (lf 5033287691)) (node (lf 95119232770189) (lf 9664315408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874766045320) (lf 7895990182247599030312) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8121032745) (lf 9002947933666353479692) (lf 8121032745) (lf 8121032745))) (node (node (lf 783713206245908614) (lf 3178857) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573477) (lf 9150548910053085855760) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 963880277192065096) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076734934150581715000) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291965446) (lf 13087653934) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 516123) (lf 117659421818926) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 891797948303196180) (lf 53332287348809) (lf 53332287348809)) (lf 9372063017957968363734))) (node (node (node (lf 9463472261) (lf 3178761) (lf 9463472261) (lf 9463472261)) (node (lf 15503646889) (lf 954870335600754742) (lf 15503646889) (lf 15503646889)) (node (lf 98531217785703672605851654) (lf 9150485866255372320796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 1108016360619688046) (lf 1892581) (lf 1892581))) (node (node (lf 42334217674757) (lf 3293509) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403384971407) (lf 7379409277394614468624) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 7084333445201925619756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8781623034677966864398) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 90170356359204) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434528969722038816768052) (lf 1108015258624950340) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286299) (lf 14228676692) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 112162400469046) (lf 4362575901) (lf 4362575901)) (node (lf 136354006221000) (lf 891802896575283236) (lf 136354006221000) (lf 136354006221000)) (lf 66527500640313))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 9371702681051725103134) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 7969822176946659196936) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3342675) (lf 112711552868493) (lf 112711552868493)) (node (lf 368657) (lf 7527046280379342618640) (lf 368657) (lf 368657)) (node (lf 43435743043599) (lf 7896161321232462676012) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 8560226081394077073430) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292311) (lf 94569274638376) (lf 12819292311) (lf 12819292311)) (node (lf 48934106488855) (lf 1062934733338279944) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150688575524852891828) (lf 9076770976141740277840) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 116561655005256) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 1071957876786708536) (lf 1826971) (lf 1826971)) (lf 16712114393)))) (node (node (node (node (lf 90119) (lf 14093884496544902529118) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1144001175226966046) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 14362083414) (lf 4362592313) (lf 4362592313)) (node (lf 6510338127) (lf 972886381565771846) (lf 6510338127) (lf 6510338127))) (node (node (lf 110510650499205) (lf 3326245) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745468587) (lf 139651063988320) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 9150548917749667250206) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7969633027961332547596) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043142) (lf 3375457) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64325255864357) (lf 9150485859658302554128) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 9150548929844295155764) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017630382) (lf 891813885987291192) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957683957892) (lf 1143993478645571600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 116559775957036) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 828747553117241358) (lf 135804653068487) (lf 135804653068487)) (lf 136905775538359))) (node (node (node (lf 873778601320824964) (lf 3219847) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 125906229502117) (lf 1116999921515298860) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7895981168451274506268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1071975468972752984) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 3391803) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 136349106503696) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181295691) (lf 9150395800859894513704) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915945) (lf 7674674275065304383502) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973581) (lf 3342697) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 92369446043676) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 9371900864724097204300) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 972886377069330500) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (node (lf 66526963769429) (lf 1062934734143586324) (lf 66526963769429) (lf 66526963769429)) (lf 9372063017957162926262))) (node (node (node (lf 11074117765) (lf 3293449) (lf 11074117765) (lf 11074117765)) (node (lf 15503581319) (lf 963875879145463872) (lf 15503581319) (lf 15503581319)) (node (lf 127007083520135) (lf 9371864809538799108124) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 7969624018563054534664) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 6346436645261274316816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 7822230229749414133804) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258007) (lf 95668115193886) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 698136016694919176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 8781587036667273412678) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 786499) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 12214599734) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 972867689868099620) (lf 761931) (lf 761931)) (lf 13872496543862660726840))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 1144026468625399884) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 7895990176750040891422) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 972852292208853000) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 532497) (lf 7379481334988652527632) (lf 532497) (lf 532497)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 139651063988259) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 698136016963354636) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 9076843033735778336848) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572064459407374) (lf 918841536836894748) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 139651399532616) (lf 4228309023) (lf 4228309023)) (node (lf 999920077649821850) (lf 108859906113604) (lf 999920077649821850) (lf 999920077649821850)) (lf 136905641107641)))) (node (node (node (node (lf 548883) (lf 17114783983) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 107213658636328) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559225) (lf 17046683744) (lf 12953559225) (lf 12953559225)) (node (lf 8523604055) (lf 1098987171132375110) (lf 8523604055) (lf 8523604055))) (node (node (lf 900799099506311300) (lf 3244337) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 92368640737296) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 7379472340983537303592) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 3490145) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 9150503874056812068880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 954863182198456374) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449944145) (lf 7674737348549831868472) (lf 7449944145) (lf 7449944145))) (node (node (lf 47830836371475) (lf 10603749406) (lf 47830836371475) (lf 47830836371475)) (node (lf 1116998273120780468) (lf 139649520484396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061571222) (lf 972862741193359374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775308983))) (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631073957) (lf 107214061289518) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 55530505150469) (lf 7822239228152575868956) (lf 55530505150469) (lf 55530505150469)) (node (lf 942181) (lf 1099005862830047336) (lf 942181) (lf 942181))) (node (node (lf 24740957888523) (lf 3408193) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 7084252365015470014480) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 9150485872852442087464) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 7674737325460087685134) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 134702859460757) (lf 100066027552796) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 1117009263874179150) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 1107994367903711300) (lf 16309182643) (lf 16309182643))) (node (node (lf 819742003734659206) (lf 13087801408) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 12080234548) (lf 1564843) (lf 1564843)) (node (lf 12691900407449987498056) (lf 85222218039318) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528440393817))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (node (lf 126456052383878) (lf 1144021520621748288) (lf 126456052383878) (lf 126456052383878)) (node (lf 8486466154191170060422) (lf 9371900838335818137628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 7969660047360073564168) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3375433) (lf 95118293049483) (lf 95118293049483)) (node (lf 385065) (lf 756683907470262288) (lf 385065) (lf 385065)) (node (lf 1062963875027697804) (lf 7379562415175108132908) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941613) (lf 9076734914359372414996) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 3539321) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639155) (lf 109961766567966) (lf 12416639155) (lf 12416639155)) (node (lf 990910679573217428) (lf 828747552714588168) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114389) (lf 8707836089169320017990) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312397) (lf 16644595832) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 1098968479434702884) (lf 680011) (lf 680011)) (lf 136905775554777))) (node (node (node (lf 1122313) (lf 3490077) (lf 1122313) (lf 1122313)) (node (lf 15637749925) (lf 13087014990) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745221) (lf 7896026205547059920926) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582794) (lf 3178841) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717969971) (lf 9371729694952907980816) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929432590) (lf 9371810776238875213870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 972867685371641892) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981059645083369476) (lf 878294295977984016) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 116559507521576) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 85221546950668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 8781695132953935151192) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579343) (lf 1116999920441557020) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 13690994764) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 118757658394692) (lf 6510321693) (lf 6510321693)) (lf 136904835801273)))) (node (node (node (node (lf 1204357) (lf 2089209) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 7822131141761518780444) (lf 1597507) (lf 1597507)) (node (lf 8523603999) (lf 972891876976427088) (lf 8523603999) (lf 8523603999))) (node (node (lf 900812294115631236) (lf 3473717) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3020201997) (lf 100065222246416) (lf 3020201997) (lf 3020201997)) (node (lf 972891882211819656) (lf 7895981175048344272936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892551) (lf 936825693676273676) (lf 1892551) (lf 1892551))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 1116971880478785552) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423888) (lf 7822338327135587500096) (lf 14027423888) (lf 14027423888)) (node (lf 893009) (lf 8560226100085774745656) (lf 893009) (lf 893009))) (node (node (lf 10256632915856606773254) (lf 13087604776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516157) (lf 109962840309806) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1098963530759962638) (lf 1777753) (lf 1777753)) (lf 140204310323415))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 12282355881) (lf 918841538447507508) (lf 12282355881) (lf 12282355881)) (node (lf 97926681115943859833552900) (lf 864776895597117468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 1108015258624950299) (lf 843843) (lf 843843))) (node (node (lf 42333143965709) (lf 3547567) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468943) (lf 9150287701274697891856) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 1116985074618318888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 8781587005880947834894) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957257) (lf 3195253) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 10469621788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 9150548947436481200212) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159669) (lf 1071971067906097220) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 963870386419851398) (lf 13691805772) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 136351522422836) (lf 1400987) (lf 1400987)) (node (lf 136903762026697) (lf 1062934734277804054) (lf 136903762026697) (lf 136903762026697)) (lf 66528440164409))) (node (node (node (lf 4764852231) (lf 3293455) (lf 4764852231) (lf 4764852231)) (node (lf 2751766537) (lf 109964249645128) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 6346436652957855711262) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362444841) (lf 6641602564839673528336) (lf 4362444841) (lf 4362444841)) (node (lf 61028331806791) (lf 918828887218683948) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726093) (lf 7969732112650693017622) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 117658348077086) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854716052) (lf 972852292208517128) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16443547861) (lf 8560262142076933308496) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 878288799225069596) (lf 14832345229) (lf 14832345229)) (node (lf 1548461) (lf 12885688384) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 936849887965347896) (lf 1810635) (lf 1810635)) (lf 16712130745))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 139651063988302) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 7896125284738862252062) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3342681) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 9371756716550672252944) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 9371900848231422787630) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 7969930278730879074340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339626117) (lf 864770297789153296) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 139649252048936) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610110881991) (lf 1044920335097200652) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 9076870070726705397868) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12953313425) (lf 878297595452440606) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 14362001486) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 127551604064324) (lf 14832804045) (lf 14832804045)) (lf 1007723))))) (node (node (node (node (node (lf 90117) (lf 1941693) (lf 90117) (lf 90117)) (node (lf 12886196368) (lf 107212987547678) (lf 12886196368) (lf 12886196368)) (node (lf 17114325167) (lf 14227865684) (lf 17114325167) (lf 17114325167)) (node (lf 1810589) (lf 135250333057092) (lf 1810589) (lf 1810589))) (node (node (lf 110510650499207) (lf 3227941) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 9150539910550412492830) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 9076770936559321677832) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 7822284257551779889168) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465169) (lf 7896026217641687826484) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712696983726) (lf 9076734923155465437220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848892909928580) (lf 954842291477438480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107974313) (lf 109962706092076) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 698139315632504846) (lf 135804250415255) (lf 135804250415255)) (lf 113039213249465437307715638))) (node (node (node (lf 1204363) (lf 3162371) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 954870334929666092) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 6641602571436743295004) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1107999867945271376) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3277113) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 116557896908816) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 783718700582027304) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 9076861010750892507148) (lf 7047028777) (lf 7047028777))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 1116971880478933008) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718215763) (lf 1117002666804510792) (lf 7718215763) (lf 7718215763)) (node (lf 7986896979) (lf 8560262128882793775160) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 11677728814) (lf 1007679) (lf 1007679)) (node (lf 66526963769431) (lf 936833944576983060) (lf 66526963769431) (lf 66526963769431)) (lf 9372063017957968363702))) (node (node (node (lf 10000343173) (lf 3211529) (lf 10000343173) (lf 10000343173)) (node (lf 15503532167) (lf 900825483422752832) (lf 15503532167) (lf 15503532167)) (node (lf 98531217821732469624815622) (lf 9371846795140289593372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1108019659154571380) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226767) (lf 711647911196475408) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 7895990184446622285868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 9076861011850404134926) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 3277175) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508531) (lf 139648446742556) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 129752774959212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 7969930297422576746566) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302683) (lf 14362001475) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 12214452278) (lf 4094074925) (lf 4094074925)) (node (lf 136354006204616) (lf 936838887815544859) (lf 136354006204616) (lf 136354006204616)) (lf 13872496543863466164312))) (node (node (node (lf 13355786375) (lf 3162391) (lf 13355786375) (lf 13355786375)) (node (lf 3825541129) (lf 112156629106755) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 7895981169550786134046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 8560117987306438590472) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3375445) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362412049) (lf 774698305979777040) (lf 4362412049) (lf 4362412049)) (node (lf 61028197556239) (lf 954857685445673004) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307497500845) (lf 8560262110191096102934) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 16577454263) (lf 95668786282536) (lf 16577454263) (lf 16577454263)) (node (lf 65426915254295) (lf 1071941932593037320) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 8707908152260916215888) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 878301993364799516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 117661166649416) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 1107986673805738040) (lf 1728715) (lf 1728715)) (lf 16712114361)))) (node (node (node (node (lf 155655) (lf 14093884496544902398014) (lf 155655) (lf 155655)) (node (lf 417827) (lf 1144021518340046878) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 136353804124246) (lf 4362575929) (lf 4362575929)) (node (lf 8523620447) (lf 1044943975603830854) (lf 8523620447) (lf 8523620447))) (node (node (lf 110512261111941) (lf 3457321) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234443) (lf 1144050657881211000) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 9371909846634584522782) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 8781289767206029213708) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 3408225) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 918813494055895056) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 9371909858729212428340) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 936849882932084792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248516) (lf 1144021517400522768) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288703145) (lf 117659287601196) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 85221681168398) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672215))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 1144021519279570988) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734143692805) (lf 7822203199355556839452) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457315920) (lf 1098997066737025112) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 3506491) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 139647641436176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99740291179273090748661770) (lf 819747496393097256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 7969822180245194080270) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3391851) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 963882476886474828) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 1044943972181000260) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 66526426865737) (lf 1071941933398343700) (lf 66526426865737) (lf 66526426865737)) (lf 9372058511608756486326))) (node (node (node (lf 11074183301) (lf 3326217) (lf 11074183301) (lf 11074183301)) (node (lf 100067236446342) (lf 963877535526600768) (lf 100067236446342) (lf 100067236446342)) (node (lf 127008023044231) (lf 954848888547295260) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3260743) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461229) (lf 6420223621556246741008) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323533) (lf 810742497369554988) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 7969930269934786052116) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437260579666835947542) (lf 98966650126366) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 121510599237781) (lf 698139315229851656) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662517) (lf 9002947965552190685254) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164980977407000588) (lf 1597536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 136351656640566) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 1044925283906158628) (lf 1007709) (lf 1007709)) (lf 13872496542763149099064))) (node (node (node (lf 1237127) (lf 3391773) (lf 1237127) (lf 1237127)) (node (lf 10920940896786378424328) (lf 116553870327875) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933703852101) (lf 9371729702649489375262) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304034852) (lf 1044909887320522760) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908652483279650832) (lf 783705505234534416) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 100949364644900102929465414) (lf 1116987273641721900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735147) (lf 8707691955289546227748) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004465157) (lf 9664225296) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 8781713142954398154832) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546511) (lf 107212853329948) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 13690847308) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 114354578554907) (lf 1810525) (lf 1810525)) (lf 16712016089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 878297596391964716) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 139654620758136) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 1107994370387132486) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438154) (lf 94567664025616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107132035209) (lf 7527046293573482151976) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958119) (lf 7674674273965792755724) (lf 1958119) (lf 1958119))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 9371864802941729341456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 9371909859828724056118) (lf 14027423944) (lf 14027423944)) (node (lf 909417) (lf 7969885253729721565240) (lf 909417) (lf 909417))) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (node (lf 1116994424628740264) (lf 98967723868206) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076770979996205891734) (lf 1044920335231418382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310421719))) (node (node (node (lf 4630585349) (lf 3326211) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284316102788) (lf 1116988373153112110) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 97926090784102505085681668) (lf 9150404801462079504412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 1108013062084804712) (lf 827459) (lf 827459))) (node (node (lf 42333143932939) (lf 3440961) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 7379400270195359711248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 918826688195428392) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835670185) (lf 7969930266636251168782) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 1144030862041055310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1108019665060905138) (lf 972891874627551300) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963857191810515078) (lf 13422362691) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 116560312827956) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 891797948437413910) (lf 119311441764553) (lf 119311441764553)) (lf 66528440393785))) (node (node (node (lf 1543577607) (lf 3162383) (lf 1543577607) (lf 1543577607)) (node (lf 126456052433030) (lf 918844280247222307) (lf 126456052433030) (lf 126456052433030)) (node (lf 1035945575395639430) (lf 9150548916650155622428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3424585) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362461201) (lf 7822176171160722800656) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132620) (lf 7527172396562072010796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742797) (lf 9076861015148939018260) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 12819308727) (lf 112160789856286) (lf 12819308727) (lf 12819308727)) (node (lf 9003002018649834406036) (lf 85221278515208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114357) (lf 9002983994349209714758) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861589) (lf 17046683683) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 12885540928) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 1107975678689460260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775554745))) (node (node (node (lf 22541129293831) (lf 3522845) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524425) (lf 136347495546947) (lf 12416524425) (lf 12416524425)) (node (lf 48933166948361) (lf 9371765731446508404766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 9002902895471056437256) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 3211609) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 6715425569931664982032) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 7822338317239982850094) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 7674737337554715590692) (lf 8523735119) (lf 8523735119))) (node (node (lf 99516339626131) (lf 878296495001272336) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 117659019165736) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748167) (lf 891797947766325260) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 8781713147352444665944) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 1144021518205829148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 136353133035596) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 118755510911044) (lf 6241820749) (lf 6241820749)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1597573) (lf 2089153) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 900827139401121836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 9371657643955939688476) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1044949473161969744) (lf 17114587351) (lf 17114587351))) (node (node (lf 1138699) (lf 3522869) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 105562780467216) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249747592) (lf 7379481348182792060968) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 7969930265536739541004) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 3309923) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 1143993478645661712) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027391120) (lf 9371864829330008408128) (lf 14027391120) (lf 14027391120)) (node (lf 860241) (lf 8707800052675719594040) (lf 860241) (lf 860241))) (node (node (lf 10256777031044682629126) (lf 11543085091) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499739) (lf 112161863598126) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 1107970730014720014) (lf 53332287348821) (lf 53332287348821)) (lf 140204310323383))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 11745435783) (lf 878307492667850806) (lf 11745435783) (lf 11745435783)) (node (lf 1630279) (lf 7822284264148849655836) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 1108015261108060268) (lf 843811) (lf 843811))) (node (node (lf 42334217707533) (lf 3178821) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 9371648630159615164432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 1144006672785195048) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 9002947934765865107470) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 9372062998708729348180) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306044981) (lf 1044953867785797700) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269787) (lf 639043) (lf 1269787) (lf 1269787)) (node (lf 855787295240175770) (lf 139650057355316) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1117012018962530504) (lf 1071941933532561430) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66528306077785))) (node (node (node (lf 4764917767) (lf 3457297) (lf 4764917767) (lf 4764917767)) (node (lf 7046766629) (lf 112155421147203) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 6715371534432717832222) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 828737102790721544) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3457357) (lf 112709673787525) (lf 112709673787525)) (node (lf 368681) (lf 6715389541134645952528) (lf 368681) (lf 368681)) (node (lf 44535523106831) (lf 954857684640317484) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726061) (lf 9076536757075279380502) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 12282388631) (lf 10603986974) (lf 12282388631) (lf 12282388631)) (node (lf 1761367) (lf 972862740790706184) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8707836094666878156880) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 878294296783290396) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 136352327729216) (lf 1548445) (lf 1548445)) (node (lf 1810587) (lf 972878684984377400) (lf 1810587) (lf 1810587)) (lf 136905775456473))) (node (node (node (lf 9740205152082650513412) (lf 3473695) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 9371864810638310735902) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8781587002582412951560) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3359067) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953267) (lf 819734302253563920) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 963865984212058158) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 8560226089090658467876) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525670533) (lf 900827137522073616) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617616424) (lf 95669054717996) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653084887) (lf 1062934733606715404) (lf 135804653084887) (lf 135804653084887)) (node (lf 113039213253971786519593046) (lf 9076897092324469669996) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12953297041) (lf 878301993499017246) (lf 12953297041) (lf 12953297041)) (node (lf 12819292335) (lf 786510) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 129752774836292) (lf 1810645) (lf 1810645)) (lf 2007277))))) (node (node (node (node (node (lf 155653) (lf 134156258083004) (lf 155653) (lf 155653)) (node (lf 12886179984) (lf 954870333990141982) (lf 12886179984) (lf 12886179984)) (node (lf 17114325151) (lf 136353669906516) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 135248185573444) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111943) (lf 3260709) (lf 110512261111943) (lf 110512261111943)) (node (lf 7181017131) (lf 117660831187030) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 9371900839435329765406) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 7527172381168909221904) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 9150404814656219037748) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 9076770951952484466724) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087519248530) (lf 963877532305375248) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136901614297269) (lf 112161729380396) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164807) (lf 698140415144149006) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672243))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 107213927219244) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 6715389547731715719196) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3309881) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 117657408552976) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7822230227550390878248) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 7674584203072756809742) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 9372062961325334003728) (lf 103916265447589) (lf 103916265447589)) (node (lf 102158438002440724053245970) (lf 1117004865827618892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111830139851395719213236274) (lf 9076861034940148318264) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 136351119769646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426882121) (lf 972862741596012564) (lf 66526426882121) (lf 66526426882121)) (lf 9372063017957968232630))) (node (node (node (lf 11074084997) (lf 3227913) (lf 11074084997) (lf 11074084997)) (node (lf 12282355847) (lf 918839882200670272) (lf 12282355847) (lf 12282355847)) (node (lf 127008023060679) (lf 918820091125661724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 5239505895649074839560) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 9150296708473952649232) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323595) (lf 9371729710346070769708) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 738671707312914452) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114908697059465) (lf 3309943) (lf 114908697059465) (lf 114908697059465)) (node (lf 65425170178103) (lf 92369580261406) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632900) (lf 130852286586990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 8560226107782356140102) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 936838892849070116) (lf 778333) (lf 778333)) (lf 13872496543863466164280))) (node (node (node (lf 10134610055) (lf 3277079) (lf 10134610055) (lf 10134610055)) (node (lf 7046897705) (lf 112163273048140) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 9371720695450234617886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 891787497708224520) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 532521) (lf 9371720687753653223440) (lf 532521) (lf 532521)) (node (lf 61029271330887) (lf 9371900847131911159852) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906480301) (lf 9076861016248450646038) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577388695) (lf 98967321215016) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003847) (lf 1098963530357309448) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440377431) (lf 8781695128555888640080) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10551960982613777399830) (lf 878307490923020316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 13422559304) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 108856349327387) (lf 1728667) (lf 1728667)) (lf 136905641238745)))) (node (node (node (node (lf 548871) (lf 14093884496544365527102) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 878296496611885096) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 1062958374113345606) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261177481) (lf 3195179) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 85771570872336) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 9372062969021915398174) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 7674512144379207122956) (lf 1908967) (lf 1908967))) (node (node (lf 96216999387275) (lf 3440993) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 7822338300747308433424) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 9372062981116543303732) (lf 6510223433) (lf 6510223433)) (node (lf 7449976937) (lf 972878680487919672) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 11543511084) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798002144061571270) (lf 891797947900542990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672183))) (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 878307492130979886) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 7895990175650529263644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 1062977065811017832) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 6198808649475800924176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 900812289685913640) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 936826793187901454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 9150548943038434689100) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1071965570347876420) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 12885426211) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 109963242962996) (lf 1548443) (lf 1548443)) (node (lf 66526963769417) (lf 1107970730417373204) (lf 66526963769417) (lf 66526963769417)) (lf 2039929))) (node (node (node (lf 738671712145571973) (lf 3178765) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 126456052433064) (lf 107215269396544) (lf 126456052433064) (lf 126456052433064)) (node (lf 963880284776317062) (lf 963856087936253980) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 7969633025762309292040) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3293511) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485265) (lf 7379454313390888255504) (lf 3154485265) (lf 3154485265)) (node (lf 1062970472298815690) (lf 7896026213243641315372) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 8781587009179482718228) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544570728498) (lf 100066161770526) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704738771093) (lf 698140414741495816) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 9076734941847163109446) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606868) (lf 16643981347) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (node (lf 761883) (lf 1062939682415673380) (lf 761883) (lf 761883)) (lf 16712130805))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 12416524453) (lf 116561319460942) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874309) (lf 7379517371482252951582) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 7674737322161552801800) (lf 15906709733) (lf 15906709733))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7822203192758487072784) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 6715425586424339398702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960527) (lf 891802890871013412) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801187861) (lf 13087408144) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 112161460944936) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 738675560435449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440279127) (lf 9076861048134287851600) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12819095703) (lf 954870333855924252) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 116561923440716) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 114359611818052) (lf 6510321749) (lf 6510321749)) (lf 16712016057)))) (node (node (node (node (lf 1106053) (lf 17114718431) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 878300894926897196) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581245) (lf 6346391615862070296604) (lf 1581245) (lf 1581245)) (node (lf 8523604047) (lf 972891874627551259) (lf 8523604047) (lf 8523604047))) (node (node (lf 900812293645844612) (lf 3391797) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 95667175669776) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 774711500119310376) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 7969822179145682452492) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 3539297) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568007182266614972436) (lf 954842291477528592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 114912656949392) (lf 900825483825446976) (lf 114912656949392) (lf 114912656949392)) (node (lf 909393) (lf 8560181064089500958776) (lf 909393) (lf 909393))) (node (node (lf 47830836371463) (lf 11274616867) (lf 47830836371463) (lf 47830836371463)) (node (lf 1116998273120780456) (lf 100067235512366) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798002144061472918) (lf 1062934733740933134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310421687))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682362613892) (lf 1116999921649516590) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 97926681079912863791333380) (lf 9371765730346996776988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 1071986464089030764) (lf 827427) (lf 827427))) (node (node (lf 42334217674763) (lf 3506497) (lf 42334217674763) (lf 42334217674763)) (node (lf 1062952877763625100) (lf 702640711941718032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 918826689403387944) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 8560226076996030562318) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 117654187327566) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1044949469739221060) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 13423370312) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 117659824472116) (lf 1466539) (lf 1466539)) (node (lf 136903762043093) (lf 936833944711200790) (lf 136903762043093) (lf 136903762043093)) (lf 66528440295513))) (node (node (node (lf 4764803079) (lf 3211535) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9371909845535072895004) (lf 1646665) (lf 1646665)) (node (lf 1089999768121016514) (lf 7674584199774221926408) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 112711552835723) (lf 3293515) (lf 112711552835723) (lf 112711552835723)) (node (lf 532527) (lf 9371702673355143708688) (lf 532527) (lf 532527)) (node (lf 1062970472097464460) (lf 900814488709169196) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742765) (lf 7305649325995941199894) (lf 7315742765) (lf 7315742765))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 12416639127) (lf 10603839518) (lf 12416639127) (lf 12416639127)) (node (lf 1098997070630109332) (lf 891797947497889800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641205973) (lf 9076770970644182138950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345237) (lf 17046683715) (lf 14832345237) (lf 14832345237)) (node (lf 1548469) (lf 116561118134336) (lf 1548469) (lf 1548469)) (node (lf 1827037) (lf 101165472186424) (lf 1827037) (lf 1827037)) (lf 16712130793))) (node (node (node (lf 9740061023700435124228) (lf 3359007) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15637881001) (lf 136352529055822) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 900806792127774750) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 7969930263337716285448) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 3277145) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 7084360451406527102992) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 963865983540903982) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 7969885242734605287460) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670547) (lf 878297594512916496) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 11275075624) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415315) (lf 936833944040112140) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260727) (lf 9076861052532334362712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671595665) (lf 878296495940796446) (lf 10671595665) (lf 10671595665)) (node (lf 12953575599) (lf 139651667968076) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 127550328700955) (lf 6241820701) (lf 6241820701)) (lf 1040507)))) (node (node (node (node (lf 1138823) (lf 17114800321) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 918841537910636588) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 6420223628153316507676) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1062963871671484496) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 4094009357) (lf 109960827043856) (lf 4094009357) (lf 4094009357)) (node (lf 1044953874296258696) (lf 7527055300772736909352) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032807) (lf 8707800028486463782924) (lf 8121032807) (lf 8121032807))) (node (node (lf 783705509597364358) (lf 3342691) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025331) (lf 9150539902853831098384) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912656949392) (lf 1144019866924728384) (lf 114912656949392) (lf 114912656949392)) (node (lf 1657385143260479568) (lf 8781587028970692018232) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10256777044239291965458) (lf 13087637548) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1007677) (lf 11677581358) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 738675560972320788) (lf 48934106603593) (lf 48934106603593)) (lf 140204310192311))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 15503581353) (lf 918841538581725238) (lf 15503581353) (lf 15503581353)) (node (lf 47834058006599) (lf 7527172387765978988572) (lf 47834058006599) (lf 47834058006599)) (node (lf 942147) (lf 1108015258960576620) (lf 942147) (lf 942147))) (node (node (lf 24740957888517) (lf 3195205) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452175) (lf 6420178585559972954128) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 954855486422417448) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 9076734911060837531662) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 79724190736521) (lf 3162487) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1144031961552781398) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 1098997064119550020) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 237595) (lf 1597518) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 119311374647496) (lf 828752501791981604) (lf 119311374647496) (lf 119311374647496)) (lf 66528306077753))) (node (node (node (lf 9597689991) (lf 3178773) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 112163272900684) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 756691604051656734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 7305739390291907379208) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293082253) (lf 3359055) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444817) (lf 7084324422609508073488) (lf 4362444817) (lf 4362444817)) (node (lf 61028331806735) (lf 963864884029276204) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 972859988790247446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 16577388723) (lf 136350046027806) (lf 16577388723) (lf 16577388723)) (node (lf 48934106587207) (lf 972852294557827080) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443416757) (lf 8781623070961850581072) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572181645) (lf 878296495806578716) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1044936279022436408) (lf 1827027) (lf 1827027)) (lf 136905775456441))) (node (node (node (lf 9740205152083120300038) (lf 3490079) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128104447385737) (lf 116554675683395) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 954849988058923038) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 8560262102494514708488) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863553039) (lf 3391835) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308920467) (lf 7822239221555506102288) (lf 16308920467) (lf 16308920467)) (node (lf 5436465225) (lf 9371909855430677545006) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485231) (lf 8707800041680603316260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 918841536031588368) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511308765289750364200) (lf 98967589650476) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 122610110881943) (lf 1071941932861472780) (lf 122610110881943) (lf 122610110881943)) (lf 113039213253971786519461942)) (node (node (lf 105563720745104) (lf 864777994370547742) (lf 105563720745104) (lf 105563720745104)) (node (lf 12819292319) (lf 16643981390) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 130852286480452) (lf 14832803997) (lf 14832803997)) (lf 2007261))))) (node (node (node (node (node (lf 548869) (lf 2089087) (lf 548869) (lf 548869)) (node (lf 303139) (lf 1116999920575774750) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 139652204838996) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 936857584546742342) (lf 6510338135) (lf 6510338135))) (node (node (lf 92918464454789) (lf 3309861) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 1144031966183538774) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 963857188119035934) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 7674485122781442850828) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 900799095546380304) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 7527172400960118521908) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663150) (lf 9076861023945032040484) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 954862087049461892) (lf 1116999919636250640) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719529) (lf 11543363628) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 738675560569667598) (lf 118211661586583) (lf 118211661586583)) (lf 136905775538391))) (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1116987273641484332) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 774704903049543708) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1062968269717995608) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3359035) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 9664462864) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 810740298346299432) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 7969732108252646506510) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 86871887822876) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 936857579513495620) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 12214255651) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 139649654702126) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 1044920335634071572) (lf 53332287332425) (lf 53332287332425)) (lf 9150697582724241866934))) (node (node (node (lf 10000375941) (lf 3260681) (lf 10000375941) (lf 10000375941)) (node (lf 15503646895) (lf 105558351306816) (lf 15503646895) (lf 15503646895)) (node (lf 118210990497927) (lf 7822338307344378200092) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 7674476113383164837896) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452239) (lf 9371657637358869921808) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 7527082324569524437036) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940559) (lf 3342711) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 698134917183275016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 8707800060372300988486) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 786467) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 936838890701586468) (lf 761939) (lf 761939)) (lf 13872496543863466033208))) (node (node (node (lf 1171591) (lf 3326231) (lf 1171591) (lf 1171591)) (node (lf 7046766601) (lf 1117004870861127756) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 7822203200455068467230) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 936823494653018120) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 335889) (lf 7084333429808762830864) (lf 335889) (lf 335889)) (node (lf 52232104501263) (lf 9150548925446248644652) (lf 52232104501263) (lf 52232104501263)) (node (lf 1067481769849749676) (lf 7674674287159932289060) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 13086867491) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 100066832859176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1107970729612066824) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440377399) (lf 9003056057440805912656) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10551960982613777399822) (lf 900827138327379996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 136352864600136) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 108862053597252) (lf 1663131) (lf 1663131)) (lf 136905641238713)))) (node (node (node (node (lf 548875) (lf 115457101795695841518534718) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 819747494782369827) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 16643981408) (lf 1581247) (lf 1581247)) (node (lf 6376054863) (lf 1071965573368102982) (lf 6376054863) (lf 6376054863))) (node (node (lf 756683911430455428) (lf 3457327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 6420241649148895789096) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 6789140486433576091660) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 7896125277042280857616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 7896125297933001785398) (lf 6510223377) (lf 6510223377)) (node (lf 909421) (lf 1044936275599589432) (lf 909421) (lf 909421))) (node (node (lf 30238650327059) (lf 13087506460) (lf 30238650327059) (lf 30238650327059)) (node (lf 136901614280873) (lf 136350985551916) (lf 136901614280873) (lf 136901614280873)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775440087))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 810742502202318980) (lf 918841538044854318) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412128261) (lf 9371729701549977747484) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1071984265065775208) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 6715317483540607893520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 900812290893873192) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 972855590743736334) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898505) (lf 3375473) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1098987168514752580) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 112162266251316) (lf 1564851) (lf 1564851)) (node (lf 12691900403601495457864) (lf 738675561106538518) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440393833))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 126455515512966) (lf 1116998268757762112) (lf 126455515512966) (lf 126455515512966)) (node (lf 1035937878814244998) (lf 9150539909450900865052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 8781289765007005958152) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787531) (lf 3342663) (lf 112709673787531) (lf 112709673787531)) (node (lf 385069) (lf 7527028265980833103888) (lf 385069) (lf 385069)) (node (lf 990906280989769868) (lf 9371765739143089799212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1071986469458493610) (lf 9002947938064399990804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940553) (lf 3506553) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 105563719991326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716114) (lf 738675560167014408) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114405) (lf 8560262136579375169606) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164998020038606860) (lf 16643981379) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581245) (lf 109964048269376) (lf 1581245) (lf 1581245)) (node (lf 778323) (lf 1071946881670430756) (lf 778323) (lf 778323)) (lf 136905775554793))) (node (node (node (lf 1630343) (lf 3473693) (lf 1630343) (lf 1630343)) (node (lf 11342749833) (lf 117660831105102) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 7822239229252087496734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 7969885227341442498568) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 9150368766067990708240) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 7822230230848925761582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 936838887815807012) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981046450943836164) (lf 878288798419763216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 11274928168) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 828747552983023628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440279095) (lf 8707908156658962727000) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 12819095695) (lf 963877533110681628) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 117661435084876) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 118753161936923) (lf 6510321741) (lf 6510321741)) (lf 16711884985)))) (node (node (node (node (lf 1138821) (lf 1148553160883421374) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 878301994438541356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581241) (lf 711654508266242076) (lf 1581241) (lf 1581241)) (node (lf 6375989279) (lf 972891879123910736) (lf 6375989279) (lf 6375989279))) (node (node (lf 900812294115631238) (lf 3424565) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3020251149) (lf 98965710602256) (lf 3020251149) (lf 3020251149)) (node (lf 1044953874766045382) (lf 7822194198753371848744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2023655) (lf 8707691942095406694412) (lf 2023655) (lf 2023655))) (node (node (lf 96217938911367) (lf 3162467) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 963849490866487312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912656949392) (lf 918839882334961728) (lf 114912656949392) (lf 114912656949392)) (node (lf 893033) (lf 7969930289725995352120) (lf 893033) (lf 893033))) (node (node (lf 47832447049751) (lf 11274838056) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116998273120764072) (lf 105564793733166) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9076798001593970114710) (lf 1071941932995690510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805995245751))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 1144021519413788718) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926681115941660810297348) (lf 7527136358968959959068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1099008061853302892) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3522881) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7822122127965194256400) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 92365419823144) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425576) (lf 8707800029585975410702) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 1144031961552699470) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 1062963868517138500) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 12080382004) (lf 1466523) (lf 1466523)) (node (lf 136903762043081) (lf 1044920335768289302) (lf 136903762043081) (lf 136903762043081)) (lf 66528440295481))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 3825541157) (lf 109956397858883) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453701) (lf 9372062967922403770396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3375437) (lf 86321394720901) (lf 86321394720901)) (node (lf 385041) (lf 6420241635954756255760) (lf 385041) (lf 385041)) (node (lf 1062970472298815628) (lf 7896107278036934131756) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7315497005) (lf 7674584207470803320854) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 16577405111) (lf 116558836432926) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269653364884) (lf 936833943771676680) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641074869) (lf 9076861042636729712710) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861581) (lf 17047249022) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (node (lf 1810643) (lf 891813891691561016) (lf 1810643) (lf 1810643)) (lf 16712130777))) (node (node (node (lf 9740205138888510980100) (lf 3408159) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637749897) (lf 139646433083459) (lf 15637749897) (lf 15637749897)) (node (lf 57730333810761) (lf 9371846796239801221150) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3293529) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 810727102998806544) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 1144009971320078382) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 9076689887159191650340) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283283) (lf 878301992559493136) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748119) (lf 972862741059141644) (lf 119311441748119) (lf 119311441748119)) (node (lf 65428660084791) (lf 9076861061328427384936) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12953313437) (lf 783713201077731358) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 14227767374) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 127553751547972) (lf 6241755165) (lf 6241755165)) (lf 1007731)))) (node (node (node (node (lf 1204359) (lf 2040001) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 107213927071788) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 7527028272577902870556) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 1071971070926241872) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885787659) (lf 3424567) (lf 2885787659) (lf 2885787659)) (node (lf 7315234829) (lf 112159850332176) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 783718699374067752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032777) (lf 8781587004781436207116) (lf 8121032777) (lf 8121032777))) (node (node (lf 783713206245908618) (lf 3457381) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 99517816152213) (lf 9371900831738748370960) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 918844280381472840) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 9002947957855609290808) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 11677319203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 66526426882133) (lf 85222083821588) (lf 66526426882133) (lf 66526426882133)) (lf 135805189939383))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 12282306695) (lf 107214598160438) (lf 12282306695) (lf 12282306695)) (node (lf 98530627489893313900199942) (lf 7822320292945868685340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 1099009161364930670) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932933) (lf 3227973) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452267) (lf 6715326490739862650896) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947140) (lf 1116985074618466344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020815994978472) (lf 8707836058382994440206) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9731956877) (lf 3211639) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 10469769244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 85221547401228) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316468) (lf 1108004263508508740) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 253979) (lf 14227767363) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 136354006221012) (lf 90170355908644) (lf 136354006221012) (lf 136354006221012)) (lf 66528305946681))) (node (node (node (lf 10134560903) (lf 3195157) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 954875276826345539) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 756691605259616286) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3457359) (lf 112710479126669) (lf 112710479126669)) (node (lf 532525) (lf 7379472327789397770256) (lf 532525) (lf 532525)) (node (lf 61028197556295) (lf 1144008871808450604) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676941) (lf 7969930271034297679894) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 139648580960286) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1044920334828765192) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 9002983999846767853648) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414155484147122316) (lf 878297595318222876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 13422411848) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1062950677531951160) (lf 1827019) (lf 1827019)) (lf 16712114409))) (node (node (node (lf 9740205152083120300036) (lf 3178789) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128105521160329) (lf 116561319559252) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 963857187447881758) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 8781623031379431981064) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794827) (lf 3440987) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089971177462849682) (lf 9371765723749927010320) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510223439) (lf 7527091336166825705524) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452463) (lf 8781587017975575740452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 79170072240144) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308769138242404392) (lf 100067101294636) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 135804250415303) (lf 1098963530625744908) (lf 135804250415303) (lf 135804250415303)) (lf 113038991888536552793096246)) (node (node (lf 10604478608) (lf 918841536971112478) (lf 10604478608) (lf 10604478608)) (node (lf 17114325175) (lf 17046683726) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 134150821412932) (lf 1810637) (lf 1810637)) (lf 2007229))))))
set_option maxRecDepth 524288 in
private def p38438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10740388dc71b861584863843f0b5e16c478184e709c217b47778499006610d487185370a7a12f478085d31d8e3a443e788fb03a2256c6208869039543c60aa8198a1df3f0446350ed8bbe1332385c64f0e1543ae2be85770bd143a6352844121cf416c49050e58ff63bf2871c41b0cca14ec21b50dd825a3a940f590dca1c320447d650df8f461bf432a50dd824a04b483f8ea48b2b2c643798b248b27164c2ee8594a1b701bc7f550d98a4e164286bc53d086d42be20d805b08b615ac86390af033d435602390d383a24212868c455219f1a9432e8eeea19b00c40168e90a1971074221819b215f42bc46550c98ac22f8a863c6850ad6110a862d0a900aa249c861c07b2183241c42450bf80be025285ec69500c6114285dc66f0fca1aea85cc041027a425201dc207007542de4a08856a16b160422850b3803200540d850b1802a06ca3e9c7270fa61e9a857c92d10c942b613f849501313efe034844e867f088c0bf833b867e0ea419d493f80de3efa0dcc63f0ef624644aa893e836b06e400f81b4a15705640c050a98cfe1a92853c0a301d542960d1815f067a0e42850c0bb1d393d9e1fe840104a53d7e7af90a11ece3d62851c1590365427e281909ea1433d7c78c4f678f7e3d9a386cf191e3a1c3478d509f81fa1bdc75c509d9eba3d643868f5aa13722b44944f5fa1363d7c3de8f16a1371f043dd8f1ea1331c9c8454eb79d6e1c5c75a509782fa0ce284ac0a301dd1ea639387608f4b1e9432587a8a1271a5c129509187ea3f4a847c11d0516028c159495f92be227e4a6889ea11b1dc43b48bcca1171a3c40887a2a1130ab415a828b01d9421e3d187a106ca163a842c0a301d9420e0e381c101d942062948732a0ff028c08d507d8636060283dc28b005141e6342805520ef110483ad06100f9419602a9064888310742205073910a24ee496893aa0e30bcc1dd506f875a0ee4155506d8d261952835c2730d260184127506980f22206440906792aa210a448c9411121419620e844120c701e4830c8c512a6210280ec01f20392b4627f850f15a1402e1e5900a91cf2534473505f8d0e1ada4a5c3c1081920de41b894aa0bb106c21a505b92a6231282cc5db0bce133a41ac835118508661038218a0af017c04850558d0e1ad2829c41b0cba11b421a50518e0a0a241dd47298e5217a201dc3070cbe00ec10d504f8cba11c4352504d82b2060a07ac4010e0d03c6078801701e9412e2fc84cea09306fc1f6810303cd411e3ac87490ca941163fa87691011410e4888913116941062f685a70c4540fe2fd8751100921e62b88fbb10f106160c28019031540f60228677065609e411a40998132005404b4829802620a4413503b8d9a12ca81ac06d206940e6314880d206f3e244844897801a000444b50358846162c34a8452a067100c40b50318ce209c435c502f86aa09d4128502d8cbe08627fbc4231fed40ae2a685bea0531c1436382b2a04f1e7441050258afe1142450c68d04a120be05482bd0231209645088a3104a20bc49e892520471dfc31886a4a04319bc35b501f83d606cc80ec0230235406e17d83baa033108c242868b08a13da67b48f171e321ed47904f69a0323d643dc8f68a0331f043db8f60a02f16042295015905e23d42d7501382b206da808c92d1145403e29385e8a01b14d42d7500b85120aaa804cd970bd1401e80189229183241c460500583d606c40118118a007255444050019052114c479855b0b5d3ffe0f5811e9ffb1c9c3d34ffb890a3fe63458fec9fef160424184509feb056c1dd4ff380960ccc0c34f9583d63e52444c83511113fc60e380ac912f16bc44b84369fdf24b447a444d884611327f6c423089d3fae2118fde9faf087c01448759fae21d27f4c6e905913f9e41c887a907f20fc43a4fe58cea1b9a7cac11b004606c246fcf9511bd3f8e36387009fc3094c3498697102d3f7e34c844e9fbb1a5c1284fdb82be06c27ecc1590361237646e8fd792b624227eac17b02ea00a27e9c28905913f462fc85509f9f18242f884ed107e23727e6c42308a53f2e211869908a53f2634c82529f8f3e7c5db4fc58a4e155a7e1c8bf10a32504428489b92b6237241ec83d11353f064aa88bc9f7f1a6412848eb92b623aa7dec86b121520e641c88de907f20fc484862891df244c4774fbb906e23b27dccb5f17ba07dc5a14fb79182241c4434fb58bfe13527d9c3cb1f453ec62d78897917a2554479486d912e25344364faf917a255449146bf8386071c08d46bd8d7a190435f4fad8c96193c3804fab8c82190c3804fa98d1e1e8a4acc95912b624ba636c3f118d93e9e0bf8558926720e44994fa58fea185437988089f470a241584fa187b21b94402486b92ae21aa7cfc21d07a20aaa44ac95711293e7621284270bd13e6e2cf85210a913e661798f9785120f441dd470985be0ba456f434f8ee20bbc1a747078e0e1924384412181f63e3208fc11f003a048245bc83d116d245e41289170c7d3e5649a8960911f24d44474f938a4e154a7c6c7f51f193e464578f8f92b621d27c6c617037e1bcc1f8880d03ce3e2e4b1887d922621f27c4c95b12b13e1e1e882ac90e325644ad88ae907720ec4384f859d3a1c3c74f4f8389fe3e0630486289eff06f42f883c103993df60df860d07c60792316c4ad099918ae31685c50c55) (ReplayFast.packedGroup 6 0x98c77348d78812204a360c2630d81204e77982631dce0954409429d80aa10742b0829d0885204e02a841d0d1a40bc1288ed706820d5c78190c70ad60a7646288cb12a624b4420886500ee00140cf41cb9b8a10d425a84bd1d22011c0e8818b03063e6401180f2813f3bec0e5829d013d1b063f68ee688171b1c77f437b8cda1b0a14ec4091df20a7403e407f8d8e1b9a03ec07d000201fa1a2cee704ea0d0e1ab8250853b210c4aa88bd1dde00cc871837a852f1b1c382409f9df6027c77980550fd63be403e884b115a233c6208680813f3bec34681cb0cda027c3618ee6813f3bec34681cb0d823bcc02a841d0cda1b446e38dc321f201e4421884b109225544568907117a223449c88cf1126204c1a08253056e3bbc21b8435096a17cc8138f030d0a0d0c1a290650886129430785650ba623f448188fb12ae244c4ad89311156235c261829705d6102c38e83a50dda082404f8286852f0a7414b83a4a04f0adc1a087fb1e02409c83a5067852a1b9a813c64f0e3e1b9c14a82eb06d61cfa409cef300aa43e403c8849120e22943608bcb0ecb1a34336837f22021ada360cef30d823b9c3d6866d0d1a1b0e13a86b68d83015487b8ef921f201e442489071126229442588ad119e210c4aa88bd0f5a1074336868d06620d041b78253056e0bac14a8eef086a12d4373864f0d8e3bfc34184430ee241d4781433186623c0c3d9837b8ff63c02198c68d21f2015420e8331083a19b43d68eef086a12d421b836920ea1fec327872f1e021b9c39e83d9066e2ea2198d0f90f5a3bbc21b85350ff63c0439e837b080e409c2df41cb9df60cc40e546818faa3c0a198c4091df21a2c1988ee704ea09441ab8f030d021fb45bb468184ea1a2c3d687b10b63408478043319dfa1a0436083311dae102477c8eef006601fc4218955117a106c21b84350a6a14f425e8ec721e63a42198c681127e3f242048ef90d16108c6e2805300fa210c425884912aa22b448388bd11f2224c2d883471e061f543b2855b0b5e3fb43588eef083600cc36190e30a7a440c7808ec7080e1c9c198832310421954409878185220eea3b2c68b0f4e1c9c87046c19dfa102477c87ad0f721efc7818f010e4e14de84585368d03102477c842306821b043408ed706b60d8477780330eca01fc3bed06711791d966e2841b006610dc21a853d00fe14d425e8ec710923a440ac8907008e2294014837d014a0c041dd81db03111a061a085b188123be4029807d1086212c424884112aa22b44838953117a23e44a388a510c60dfc1be83010eca43f478185630b5e16c40d085ed0c1a0f8c34046378f0218dc3be46819b8e1f7c78087210efe1df43409038a1fb1f3c870cf011dde1ea601990e28ecb014c77c8eef083600cc21b84350d8614d429e84bd1e063b1c7488563008e067c0a981d103111b0e019843721c614d4780866f0f511b062048ef90d16108c3dc87bf1e063c0433787270caa3c0c780868b1b8a3f342c285890ffa17a4366853688131a2c2118489089d072e77e8efb1de6107402a81cb21f201e442588ad119e43842048ee706ae0d5478190c71dad102677d805521f201e4870868d08121eb442588ad119e10743608ed7218e3c0c36186831dfe204438382391f561ada361c0551df643e403c884b115a233c20e84090f5a210c4aa88bd0886156c88485be8d83015487c807921c21a3420487ad109622b4467884312aa246420e90fd1e061a143d984431e021da43b2866f0d6e1a3411c86c10c7e267c4e982d5103626b2360c6c10d861c1477f50e188121eb402a90f900f2212c45688cf083a442c76b90c721c23c0a885c849120e224c42588ad119e210c4aa88bd22163b9c886c68d205d442e20e836921fa3c0c34284430ab61dc48818375036e05640af8ba9220f0f5419a51038d1a094c15b82eb0dae10d4777440980aa43e403c884b115a233c20e91031e06431c76b84090fd61a348178ee700aa43e403c8849120e229488351098a6a10dc777510786820dfc8808b768813440c78187eb0d0a2734204510380aa43e403c8849120e229442588ad119e1f6c87083571dce0d041bf910316ed44164ab890b0c49440e3ed9101847243fe16a8ba4a1c31a3483a90fb0d06438477f50fb883a110c2ad90faa1fb1f6c1b2858321f71e944088536a1f300cc77747778d0e1c12204c055083a01f45e58843109625544568eef123222f44678033086a110c36987770c7d072e77980551df2072c87b8ee70d1a09d41288357081143de3d68055083a1ee43df807d1e063c0442586890cde1c9c45688cf20ea0d9476b856108861a0c77f88110d6e08e43835075883a1e9c845855b1dfe1a0c22144099e0641d462041cb9dfa3be4779868d039609d481782511dae0d5c2b0859316e5072e77980551df23b9c03e884b115a233c6208f031082254c4318849120e229447c868d03963a942048ed706ca094c87ac2c70a6f1c3c77f44099d4a3104781841d1b861584221843f0b5e16c434186090bda3bfc163909306820dfc0d08409107e079a0e5cef300aa3be403e884b115a233c6208f031086255445e841d00e203dc0e58ed70a6e05447778033086e14f429a8ec721e70744023904c98831074342855f088514de24c87d51611072e77980551df201f442588ad11f2233c4218955117a)) (q (ReplayFast.packedGroup 6 0x3b9c18a8ed704ee025c047849500863be4777877f1d8d0c5620e812500b609dc04b808f06f612540218ef91dde3b1c2b083150f5a22623bfc41d0d1a09441a083651e061a142af87b911e50dee1a088a0862b22640b7865706f502b60398e551df602b40e5c4230d16123422740ad80e6395477d80ad0fda3bcc18a87b10d661a9c24a8ef903963bba2acc043011d15562aa85d70ab1072e3d6841d04a20d041b28f030d0a157c4798ec70086023c12782b706c21b040a18e911d4a00e402c809d1882231c46688c5119225544838953128222f44a288f110ae18dc3bf85af020e201c318853509d2072c77f8fe31df923ce29e803d0b5e23cc47b8955120e22f44a284370c621dfa3d8c3150fd63be477982770d1a094404a836500863c0c7778ec70abe14f45f08be30a4e15442ea858c862b3bcc76b87b1092a3be42b086a70d660944127831516e61b0417282db17ae402c5c5489982aa14f4445c19f0b5e219c45688f88f633b5c77982770d1a094404a80430f621f9477c831521911ec67638ee71e020cec1858bac862b1e442c9426ba1ba2322056cefb00e63954056910d1df601cc72a80ad214e12540abcef31df23b5c2b0805b1df601cc72a827f06d21074346825106820d5c7818593218e2dcc60588cb04d61ec4496888b1e02219449a819f1132055c0aa83151d8e0cb45da50dd9282215c08250a784fe1af22d8c107216e23221bdc7b9205e3c0a056cee706f616c476b8277015a1af2817c6890d6d02b624a8ef91de637143468251049e0d9478187b90abe2aa40448c0b13a2069c014810d051e02b43dfc5e30bbe16322d8c27706f61af477984951df215843468ee71df23a4477780390b621adc3378f010a763ec487145b18f7e16c2481c4bd10070a7c5c2437b86f60954360c0410292023a319c041029202421bdc27702922a420b7c03d0a7a055421b819f1176027e4a9886280e73bec04f807302de0dec3f386c086f705bc40180730d163bbc330837b1df905be7738263223205bc86e8ed682df01cc40184091df243e4318862f00a601ec421884b12aa22b445e885f128e05bc78187b90ac60d1c3bf416f900643e4345842300e6195c31981251dde19843328efd1e021c9c32a89031d8e14f40aa843302de12d40e486db01e1240e0968ea5024a011c0e890d30dba429a401c8030fda3b9c1318ee7205e3be477980730c6218bc8878f0312064452887c7d5100540be40180730fca1b0249cc8cd12721dfa812c54d0d81200e779880304aa01540928263025a04cc7738ea51d221a3481782511dae0d5c8128f02a1f70c9c18d83baa1eb43e403d4803824a01cc779812d1d4a04cc4018e9092070154620855f0f722334462890712a62514420877f00f60d041a3802f1dae3b1c0f58fd89007028c02a90f900f6212c42088ad12a6233c431868d21ea3c0c08d811d03c23d9c0f582bd1dae200c1a082390332054c0aa8ec7008e266401448038c6618bc221855b1b8a1e9c39790fb0776200c77e407380e61fb4481910f1de643e488d8ed700a6444c03d511b82664374748510f80e61f54887407380e644660998e90a2030cb40c2476589321af2198c155033d01ce346833104aa09441a0824f07f601cc0928dc504c60b8c0968ee71d4a40bc1ab835101460af476b8f03077610448128ef30846446477c87650ac622ec4a98863033e054c0aa9101005144662448bcea04b1a3412a8251068243d42b588cb125a21940d081e120fd0cc6092833100a601440998ed71d4a409474850b58d16108c85a454b8a96170a198d0f9066142d624490b4a22f07ac08d5115825a3a92198c07b06623bcc889c8430812255445e87658eca3be2888c64d00510cc6198910f9e060154092812d02663a9474890f5118a254c42090f92217015403d50f5883a431c76b902583d641fa41ac8bd12aa14de421807a86630cc4812434580a601ea198d0f90d120d1402a812d1d4a14dc19888351df11d9687a8eee8663015403d8055083a1a246e2884b115a233c198825305860af41638eff0d06110c2ad87a70e5e200c1dd43319092241c452884b115a233c4218955117a0d0419887648b0b16142f4483580f63bbc425883521e9440e2a18f00a203011c76350259de6409477c8eef006643d445e8955108601ec02990351dad43d6019841b02663a4421a8437096a14f48698ec6a04b108c3448489204914de77e86890a6e093c09690f51d49434e0238125025a434c7524537824a04b40998ea50a6e3a4287ec1d1008e03b229bcefd0d1214dc3978dc521fa094c15e82c3077610540eb82048a6f14dc87ec0a30472047204fc1db013d438634686b6a0eb418403e50278e021e1432a436380aa31021aec35d06c60eea0edc1db0ff61b0678086651ddd076e77e86611ddd027e77d809f0d82076a14ec6850539076e0ed868d11ad371e4aa89190c7d24f6342841d218e15ac46687831273241c4a248d78cda095435b481392a624f20edc81311ae24e478182551dde3be434584231dfa0944127826306820fec773902f06a23b5c2b181da9b87210c03b49398d16095449c825083b7014c6e2841b006601dc421884112aa254c45e886321c610d421b819f1e0212f429a853d02a63a447638047065a00a40c480a503b60eea49cc357120524c63be80769207) (q (ReplayFast.packedGroup 6 0x433648588e592ae2392864c41b0cba435a21ac41d086923e633e88f8a16b106c21b50a787aa0eea748c8110f4139560938078928f01ac1b290929253000c3d687bd0f4e1c9c78048f99252251c81141d79caa075c47c855b1d223bcc8538ed70b16000c78187b50cfa3a44779806f08fa099c85a88ad1096446c03e50b5800624a486750a7800611f4133805321ea000c23e8267109622b449490a71e0619f43da90cea14f156c74890759de61dfe34c877e9d23000c23e841d0cfe0154748502583a2060277dc65b0f7642a2658d04f1ddd23e665288f8976700bc03d493984ce2daa47cce5503ae3bcc02a800308fa24e4620882e886b158422141d783ae3bec2118ef9214e16dc47c41d79caa000c0eb84751ddd075e72a8ef903ae3bec21a8ec719623b9c0178efb1df2075c72a800304ce2dac83a807b204a212c78188ad12522eca812c357127d32c677c800304ce2ddc3de87b71e023c0c393857f0d2a1e9c65883651dad32c6017800304ce014c03d884b115a24a48128f030f6e2ecc658502588461a54037845291db15b42e988ed129a23fa21acefb1df2075c72a800304ce409477390a70afe16047818ed70cfa014c85a8cb1086a434285ac0030f5e3c041968417072d429e6528efa9767000c1338bb2a1371a444a04435886a3bba83ac0531dae40e61aa893ea04b3bec77c81d71caa000c13390250afe3c0c3db8b76a04b3be40eb8e550006099c5bb87bd20563c0280bc0691f993bee77d8ef8a01744144724fdfa18e1f5c7814efd8cb61ebc85443438d2e0d0a77dcef31caa000c23481d704ce1a6c24d8b6a9d2324e42214849a18e20be78186970eff000c38b87131dfa3bfc2c4c6c70a97204438041d780061a6c14087ef0b123b5c03581d708461a6480b41d780061a6c14085891dae3954779849b00aa000c234867f083a01ac2e0855b088623144a9884103ae3b1c0ac857d00aa37142a590eb1f3a1dfc01590cd014e00a20ebc055000611a41aa806b04ce37140178079024a04b40998ea51d2207ac8028fdb105e0b0c1dd81d7082207f221ac0330006197420d82671246249c4aa8907117a212421a8079096a04cc8698e90994b01bc7e5477f800619fc20e84690b82156c22188c712aa22f43bf85c2914f3ebc85445899caa014c00182670b121154453842300de1a64777803300f6212c456892917663c0c2bf84529767000c33e90d10f5e2eb638b90e51e01229e2c484551caa014c001869b05023bcc20e867f1272431c2218f030ab60d5c5d645899caa000c34d82810b120d045d988a6977f426c4254bb380a6000c20e867f08d224e486384431e06156c5d6c7a5102225063898efe9273000c2348267118a254c42090f48b13162445348f980de3f7a453d0db1de51626029800304ce10742348bbf06ae0e1c11c8f03179e2e6486382d320e916162c4858490c701b485a485f8d16113e211844e80e704b403a40039df601cc34584230006115442f45538bf2154a227c455089d217e037844e8637182c81c40978b4e3012039c09700e6018472a407380e63bca04bcef30636025c3f58efa812f3bcc42f809690a7254c429485f9df6217c13f800308aa1af477d485f80e6395218dc31b1df1025e04b8ef290af010c04a482783d606ca3b2c0910d03005c88b40978636025c77c431b80061164777429d84ee1af204bcefb0d1a3b9c001845500e6395413b86bb21763bbc3368f011dfa025402180411d8e0cec7488097061612f45d9829d175d01ce0398002862b256c45383a4853b17e426b407388ba3bba001c07300de01cc030800283370d0420b839480073bec0018072818f1c9c3d040978cde440c77740039caa025c3f6806b1dae0c5477c80671d4a025c13a868d1de6013c09685611b8a066c06380031d8e0a741c98395049a0c6c19383f5056e0eec15f8eff09d216c4205429d86820d5c14e8f02862b025c3f890f900ce3a940358ed704ea1a34779804f025a066e20e8dc500ee212c45688cf218e102c7818eff06ae0e4c1ca824d07920fd415f83bb06360bdc76387a70ab6031e0178155033601da04bc0611dce395477980c700d6019c76b8ea5062a04b47798ef91caa025c34043159caa019c752812d1caa43e47798e55018e3be40358ed70ac2019c7528ee7009e01dc0cd876500d63b5c12a823f047643dc5e590ff1552063c5ed81f916b9031e0358ee7083a013c76b80c70f5a1f6c3f28f031e021a142b58347218e1c8449c40c780ce3a9476b804f002a007c18a812d21f2107403b88431096255445688bd109e233c2058eff0efe060c0e481d11d22027406280c7052a12d477784bd1dfa1ec6336807e8eff4094884431580ce3a9487c804f062a04b403b440b8d0613a422043159d8e05540338ea50d1a3b9c20e804f0042210c4258955115a22f442f88cf218e3c0c777819b0ab60c5429a843702e20c2c31786570cc23c042208efd0e4e13a42058654833721044a98863109622b4467884312aa209c20e8443033610fc31d80ff00250dee3278704862b3b1c18a8f010cca150c21b43158cde1c9c3b087a705e6441a0abcec71dce3c0419d830b0a86329204bc347053901ce77d80731caa072c04b40ad8086024204bc0ad00e6395477d8097221a01cc72a8efb015a025c09290ad0fda055a04bcef3024a) (ReplayFast.packedGroup 6 0x1d44410400383ae055c2458ef903a60ad477382af02b2010c34c818b00063bbc32e84550846017c81a84531e06156c33e83270d4a2094492837d125a0c0447a900d030d0c9e0eb8157056a3b9c1328002856b09cc81c42af83ae122c77c81d30d32000c77784550846055c02f8ec70a7a222c80088bc83a7055c00187c10f6a1eec7738f031e02162c34a83590fa5062e00181d71dde19742458ef908aa108c0ab805f1b8a0d0434c893f1f920954139808b1dce0e2481a84531e06156c33e86a51f5e2494763892d02b23f6447a80291ece16bc14785350a7641340c38f0103a60c8c1dd415783ae018476b818b00b63bcc34c8fed0006055c77381d71dae062c02b8ea500b63bcc34c82650846002c030845509163be477787c10cba0abc229855b112e14d429e8ec700860ad404683271e0619f441288f906fa22b41808867030e067401188f0864f3b5c02d9074856b1a642118061127e093c5bb808f07f61e44086836705f200a2157ced70316016c77981571dce0d1c3bf8f028317055c0eb8061021220bc34c844e82df0abc1d582b482af075c03081571df2062c0b781088317075c0ab8ef900c23b5c02d8ef302df1a642458fec82af000c76b816f00ae3a940eb827300c2016c7798699049e371449f835106a60af41dd8341001a055c78185630f6a3fb422a83271dde3b1c32e8897008614d40c5432780061ed433e845511e63bba0b7c1d704e6042449f834102ae3c0c76b856300061ed46e2816f08aa3bbc44c8ec700860c9c209894091e3078408d48c588e24322451c1d700c63fb484d800282df042445181d700c6000c42b8ec71dde106c32e847102dd228e21181d70ab6158c85e8f02905f000c7738265105e3be476b87c103ae228c33e8563068e209447c837d115a0c044338331033e3b1c0a98043030e14d42d788f511ee24b44838925128a408a451cf030efe0422445c03d219121260e88181004603aa417c1d70212000c4a0848b00c61dee3488fec8713000c3e083891df110de1fd8f98882709cc030906b0d260afc162882e8727056420941db8602061a084c1d70006076c0848ef90f821ed477381571e0504267798003086e04220abc06104e60d0a084c1d702ae076c3d680431de6000c03081091dae1dec773827306863c0c3d78eef1e0215341968393030e0d040a990ae8ef7076c00187bd175904260ed800302123b9c1c4c7b71e061a5c2c183651251076e0ed80030d363bcc77c84650712125c5f3438983ae01840018ef303b63be4232815700861dec1398343011e3c0c2af8c41118a254c47885af0a6a21242c981d704e62dcc030800305ca1c4c5eb8eff07122196349825090930d5482681f51fb11dee77981db1df2055c773877b1dae000c33f841d08ca158442484428ef73b9c77c8ef302b21dec424c8cd120e249c001867f04ca32c23bdc1d700c2000c232867f083a110c620855b1e06104e1b281b683b7055c7798003086e1dec0ed8ee703ae09cc5bb806100063714168871305ca2e9477f8bdb0d260b1415f8413105f09441a883ba83b720bc76b81db000619fc20e82650d4a24844a988c5109120be0eb877b03b6000c0ac806117ce19fc20e826516ee1a940468921124a2aa44a9892d118a228c221855b036e0d0411c837f05a62e923bdc7ef1dce1dec76b81db000619fc20e82650d4a24844a988c51fbd1dee0eb806103b6000c33f82650d4a000c132815903ae010c33f841d124224944a9892d118a228c221855b214606dc1a0837d060242ac0c381f50b7202b23bac08f0c63005c08e419b8d1e3a420abc1571d8e000c77981d700c209cc1a18f0303363be4232855f0f6a222a18ec6310ef5066e7798003086e075c0ab827300c20d0c7818ec700063bcc3ba87ad1dde042476b8155033642ba084c00303ae09cc03083431e061ebc78087ad1de637141aa824b04a20e4c1ca869307920c741fa8eff0776042415e857d1d4a40cc2748bff0ed62f0a3bac1d704e601841a18f03000619fc20e90d71dae05542b590c7118e23344658955120e24b448c894510ca067c1a0824b04a21a4c77f89cd1dfe3c0c3f48775105e302a86bc1d704e601841a18f03000619fc20e8355049609443498eff0212156c2be84432066231c4668955120e24644a28775139b3c0432d87210ef61bac31f87ef13991dd6001867f083a1fa44e68bcb18263bbc3ba865d0dd618fa084c2b703ae06d40db81e10032023c09281131d4a102c27488c9216e0422417c61b2065055e77981571df23b1c77390d7105d3ebe01e904f1f5e432286bc0030f8211942af888b988223144a988f10b5e14f4777415782ae000c779843788b63bba0abcec703ae222c76b8eef00be3b9c77984370fa2055c78147d186ca3f720abcec71dce3bbc21b80031dce1edc777826516d62ddc2dc87e102ad10de01e80030cba19fc20e82550fa23c0c3db86a5124624844aa8953117a231421b84430a6a150c2ad8f010fc216fa80fc05f0286407a3e8c2550b060d9434b87d091173bcc76381551dce222c0014ffd8cfe0d1c3db856b104a0dfa445ceef111620ba3e8c03d0006197433f841d12521a944918955117a10dc2a18f010fa23ff2445c347215d0c9e19381d30316060429a81531115434e1ab90d18d2e09320c5c32703a6062a867c06f1fd9)))) (q (q (ReplayFast.packedGroup 6 0x9dc047403b9e0e3f7c33f84650cbe408c80a8f250f821a944918fc1200600ec7698159205b076c7a050238056010c0208f411da63a8c29e901f85322e0a80ac2731d214016049804504de3a427efc255162e3c1c0228e90962f096c12b8f77055e3c92587c09300be3dd4587802b008a010c0208f411e0e3b4c751853d05322c5c14c8b831ff23dda5c1c25b08e23b6258bc455091a3b6412d8f76961f024c5c19056926b135c7bb49138e263f7a049c9131d4601040498f5700c624d47bb848d012124d60498f5700c6244c751804116460242463c4f51541024e7728b0f1d86015c4898ea300823dd421d85610b26231c030893501263ddc12a827304de19fc2328f251e0e110c3e0865f2009231e22a8ee50ac23b0c02b8b171eee19fc2218899124e231c7e080611e82222c769855904aa09cc82787c11e492c5e77285611d86124c7b684db02622c5a587c9131d46010402e808f1dca3dd412a826f1e0e2c3c22a827304ee3c947bb87c10cbe2c8c7ab805b0ac219fc2219005a1ce42a25c1c48d16463dda587c9131d460174495c0410121244e7ba89131d8624ac7a0809900ba02bc5878b83053209bc7834b8381222e0c800c04502dd3b6633482191f6e42d2587c46b08e211647b68ed91eed24ae4898ec300ba02bc7728f75200224ac58790051ead2c3e7ba8ee512263b0c02e9001125610ec2b08593161e40547bb4b0f815e124c7a08f6d09a212e4587501580ba23dc806c7131ef124ae22a81371eda121c24985591eae3d047bb8ed300b6158401c867f12562312800c4551dca3dd412a9001026e3db424384931eae164c7bb8f4100b6158433f80390cba110c46388991f82249c85a86a50b523022800c0af04de4002135c26b088532c6346867104a2093c11a84370465244e48981291dca3dd48068f570b2632c2806c0af200b121c7a08f6d09a212e454f4913825202bc7ba89130b26018c048804520033c1c0b782991525244e772891319623d5a0e5c06303953fde80a88ca9fbf1dec7bc4fc9a006086a7e1c045011d3b667fd8f569647121c26b49538432417414a895289af1c6c7b641db807e42d410d853503b5134626885d909ad23e640888f8964300f476c4b1d96422c8c2cd8b1c914f197445388fc9f7f0b1c4a0c69304a523de16388f6927b24f42b089409f5f14d41808184886b016c21a4fa78d260a5a76ac2a50d963b527d0c6271046242a2d8c05908160ae42d84f9989b62a827cac2f306693d9e34b824e9e0b0bec8404f0385221952780d0ef08153bfe15c8aea9df719fc32e90e89dab0294149491b92363b5277cc7570a9d3bde330809d00720a7c779c0c91f864172777cfab20bd3b9e343866d0d6d3b6e25b90529db314f42194ed78cde1a243e786b69d8f0ffc1dd4ea5839207fa3d5cfad0f553a4602f808e9b8b1f8c1cb4d218d223f32658c56115492eb638d8002939b168c552495b83a206124abc1911051255639387cd0335254e25a80ee929b05dc0b049458cb61ef435248fd807223f24a1c66521691f463e88106928315ac782493d9db2157c76d493785ea058249ac27700c2024a496c62f20b91f4685b87d0925743bc22149298bf224962a8891f8bc6133a48ec5611a41246e2b085631ded246613b86b89227018c22649118c3e07ca483c4af1fe124166e085e8920312e482e48ff8b462f8a47ec4b920a5032e065802891f73eac82a48f99f5a066a47bc693049d0e26345838891eb056485248f38d1e437a478c697210d238602e8fec91b7016c86548d988d24312424c0471091235602d893c91a7019480248cd80ca3e521c9c06b072522f62328efa9173107486348ad82b641f2455c207205922a63089044914717e47d341cd837a07320f3c1bf03cd085e10382168437081c10d41cf837a073a219c41b086510e620d843883d306fc0f441e5837e07920f1c1bf03c5110e20e8442901f1fd4407480b8fea202a404c7f5101110fe20e843e901b1fd4406488b88e2222a439c8b910e5227648989108d8322b4360484b915a212a255c90709551d9648387649133241c4664859920e2162335c9350cd5225e49a88da90b724d442d488d929a234a362c9570d89208e4ab88228fa7255c3e9486792ae2362412c95b1049213e4ad889c906724b44a1428792aa0a1a418c955109d1dfe4a9877e8e4b24dc39246c592561b12335c91f0cd518fe48e863e905f246c31f45d3920a174a416c8ff0ba520ae48085d2904b23ec2e9482391fa174a292c8e10a4912ae46a84aa874b22ac1d247d391520e92143c88d050d004e41680128fa320ac009477f9046004a3b2c83100251b0641980128d03136c220440b80b2102a2c5c05f0d810d8e23383628a67108c7df44b3884a40ea12fc617209100ee12f803a88a701b47fb44518d1a40c20b0c1c502c1104e21284b283bf07040ef4389884611421a8c4270a6507ce0e181f2856b01ac3e842af80d644320abc06f1f9104262ff8fa08007000c779810900b23a940eb814300063bcc08481d702ae017c15780591d4a1a0404742af80063bcc08480591d4a075c0ab805f055e0ad40468f95064f06b411c811e856b075c0018ef302120164752814303ae000c779810900b23a940ab805f0ec90abe0eb80031de6042402c8ea5203e055a001c0031145074e2388fae8317) (ReplayFast.packedGroup 6 0x21047b68fc12006416c04f8443217a3c1c33481cb105742d482e85f30a42130c44b882aa17b019c34680011d0a015471d8cb104e2005c02582511da60d0485e8ee502aa06640f08147023542f60338e3b1962005c856c147222d32c61388cb0a14b3de41a9901921490d4e7bc80011d0a3b0c02882b9025a42b479290cb20b6214c346827521ae041c04d809d1d4642f47ab806f127e093c1a982c9051243740e8804701d6053485250dd9d8642b479280011d0a3de4865827520b6014485e8f57127e0d04346806f055e3b9404f8ed302aa067c2ad8fcca1af13742748f6d1eae01bc7fd50cba15a3c9486480011d0a04b40288093108201d2864c0011d0a00ac018802f1e0e3b4c863c27b0ce20ca411a50ad80023a1485690c580663d02856c0011d0a04b47bc80510126421c42188412006416c34690bd1eae42b42288f07217f42bc77d8f7aa17b239c2054efb86123bea857c66f0fbe1ad2856cf79090a429638a8f6ca137201c4105087800201d4742507da18201d2830c06d1ff140c6334905ca0331a2c8184efb8cce086a480c669120104d6341802d026a13648324935895a1b3a489c2f306cd1aee29e8ed881273de40008e8501263bec7bb86bb126a3a8c02489128d77115412a80011d0a098c12c8f251e0e1a3433886bb1e821fc458bc4731ee924d677d8f770056005412a80011d0a098c12c81331e4a3c1c34682af009619c41288ee51e823b4c1a0805302aa01dc42188411f82027c0cf855b126a3db480c8f570ac23dd43f8848f0d7524d60008e85126a2c5c7ab50458fe2123c35e5031890a14ca803c68b0fe2122435d4ca98fe21ada58bcffb1ff23db424484b916423dd2049cf7900023a140498ea3162e32a48038f0704aa00047428671046a08cc81882631e4940c622a825520d61a3435d83850499401e00082591d093f260358cb0962f00047428b171eae32a40008e851226095471d806f19613bee00082671d092c8e34c824e962f00047428b171d862c8c654c2671eed2c8e12a80011d0a38ec12c8f0700ce32c258bc02d024e016a49ac68300aa00b426c8135124300ec220409380023a14049891384b23c1a473c0011d0a1a0622e8f4080b7014402d40938d02024c79246818002098c742409384aa3de40008e851c76099c0498f771eda32c403780671eae3b0c274812d029a2a82049c25500023a1471d813904ce3ddc3388cb1046a013c037806706523d5c7618ed308c600bc02dc40b0077418403b4001812600ec0008f2500b63ddc0a490ac80b70184049804100023c9402d82730129016e02d803a81270004792827301250a763188090812700ec0498f6d0922053c04c40939d4604dc0498ee51e82106c01c84b9053a1a04761809d00ae01840498ee51d46215c04a8ed3008a0554783820705321dfc42680c88d03050c04c429d8076125414e40938076024c248849512690a7638d8f7681273a8c14e8f41013242fc0228f0702de2c5c14c809309e612e42688c92853b09dc340400180761a0424a80010f5a0a72340cf7716461a02416c4b50a251a067bb803b0e363db4248851a839700dc14c8218827b00f4183821a800300ec0e58f770002016e24884d68003072c7bb8265000200ec2cc8e391c7a1a041378f07040e197c09e8309060e3dec76980430a9a3d040c3803f02a60564772805b12263d5a02dc41b0cfe116c02d90a91df6248c4908fc11052416c82e90b5094e110c2f985210c1e1524473882c922701840e58912827b072c7bb8265027a01840488b23829e135a340c00100c2215c769868106160c1c7bd8f07008a229e33b82348d0301840e58f7704ca025409ec0451e8204f478341cb8002018401d8e3b092a09dc822868d10ae3c1c85d8ed304ae3dec18687eb1951000601d800103963ddc24a82770d1a42ea0e5c03b1e820c04030836904ca197409e8f07008a09bc0e5413d8cba01847e48b2302790006180806106d23dec4538f070676095c333868104ee3ddc5918001027b3fac7ab400180c23c1c12b868104ee3ddc59180ad0002118404940018cfe42a449189212006416c10d8001006e1104751813d02963b0c26d8f6c9f9300fc22d821b200e42a2591c03b08aa122c7ab8f41215200fc7e489228d0300ec0218857011e122c24a8f570d023dda453cf7b00c20da401d8e3b008a09bc8228f7704ca196c0e5c1cb1eae023c04a86818cfe00ec22a849121523db47a08921114e416c751813d1d86016434041cb84de0114030848b0d3224fc85f824f05e60fec1b3403ba062072c7bb8b2300753bce2ea8590807740c4031803b1de63c1c0228094a0eb1904119506b87a23e8a0e5c1cb2061414e07084d0807740c4031803b011a3bcc783827d1227244c7bb50319de63c1c13790311de63c1c824c04500c20252822c27d008a0184658503b8ce208ca818c03b012600ec04680831de63c1c0228e3b09e632c424b4ef39e8200fc334803b024a3dd40a1814f02923b0c7b68ea308d60a6425c809d1de540162798f41041a3a8c0b784d1053212e45c24fdf807e19a48118307161f230c444821a8127053c7b6403b9eea024c5878f571fbe4014783803b0056010c0208f411da63a8c22c853d05323b6201dcf7501262c3c7ab9005007540563348f40807700ec80a8f76a04714f485a501580be)) (q (ReplayFast.packedGroup 6 0x82415d4827904e3b92867cf41162e3dd2413c1db00ca00047428f7708d24324420867f20b6110c2ad80931f7e0b1c41380230346048a413c1db00ca209a864c995000201ec742502d82ba060280ac1db00ce00047428f77202a3d5c2348055132a40b475190c7806204cc834900ca05b3ddc0ed809301460b1c08e814109ad40560ed809300d240b475180a3058e4052856c1db014601a404986911f9a0d1477290ab9f7e0b1c0d68122868b265400083451d09421e2418f74a05b3ddc049869103b601a422780011d0a00c4106901f132a04cc8068281110e3efc860835500f2014c772501f812623dc0ed5015827e04727e4c1331d453ebe3378ec38d0e1f7c35b48e783b6024c22a8dc511ce3d5a6e2c0690ef52c5e0178bb30efa23124a1c543128526560ed809304aa23de03388f692b70c0410d48d9a16a3ebc10d48ad81d206121bdc64b06f50b160178473204508be0248232842f0c1c10b41db80023a147618051012604b40ed8f77045e3c94864827511b23dec1628ed30e563c1c338845120be11543f880771eea210c7e090e31e811cae12c8667061a407a162c1db1eee08bc79280011d0a10447838259058a3d02208c04b218d0b160ed8f77045e3c9413a90c900023a14761812d00a20b1444390c100f2115423986bd0fe23dd2162c09303b63ddc1178f2511b23dec33390c90432072c751804703b63ddc1178f2504ea024c71d82cf05be2d8c5b482c5057e074420888ad077508be0008e851d8604b40288263132a3c1c018908710863f048018efb1ef608bc7a08301060e19a476981cb0e56256c751499580023a1413181db1eee3b0c09680930d26014471d867104e2417c3d68f41083600cc8438843108e20c48088b1700d63f24128804900960d047518ed3013a26541bf837d10520b7c0b280c4962f076c7bb8671012609c482f845100023a141318ec3025a38ec54887eb162e01bc2428cb10092054258bcf751eae164c772856116e5236633782750fce417a3fec27104691cae0008e85006614d42a68b172169105639582fe845f00047428263006204b402880751086400c80a821a83b71ff40ed80011d0a099c761812d01261a4c0288e3b045e3b4c01780791082214c46c818d00d6093c12882b7058a0afc1ad83bb15222dac38d8f6d0a222db45b78b750bde053420a8f831d462da4484809d1f1e3df408248d98ffa00047428ec300a2099c096822f1da600bc03c884303b63b940aa8a91132a265c414871b013a3db40a68ea2909301ac1aa8250845f1ff40ed80011d0a099c761812d01261a4c0288e3b109201ac0ac824f04a20b1415f835b077608bc78380310cbe433c03c88431f82400c816422f80960cbc11783d7215521260008e85218a00047428ec300a204b40ed87fd1b8a236413380791086400c8568f07201a22ac75182951092053426b50ad8ffa00047428ec300a2099c096807910863f040ed8dc511b23dec32d80930d26012c1178f41216a14d40c2818707ae007c12781d11f4523667bd865b00023a14133869b060242b4421900320fa086c783832916d63c9438d87bd1eda2ddc46c87f309063d5a83ec001218a3a123fec0930d2600043fe8e849b8b076c0008e8504ce3b0c0968051217a3c1c018865f1b8a0c0480fc21b20fa221a6e2cec303b642f478390cf1b8a407a867c0011d0a099c0238ea31e82403423a88872182395280fc0011d0a00c40c381810a6a15340e88f411eea407c75150bd809619dc19982349b8b076c04986931c76007c0ad824f04a20b1415f836707760cb42088dc483b7000474282671d8604b4049869300a238ec85e8f5700de113c7a0803300f2210c7e0900309ae3f347f684831eea23148718ed31ef6076c0ac815d02b6164440a8707058a0afc3ff83ba83b719740008e85006642d429a82671fe63c1c80681db008e3a8a85ecf41217a3dd433f80011d0a11a41338ec3025a0144019865d00f2210c42090c11f82416c49390b5088642a429a855b21971eb42df50bd8cfe0004742846904ce3b0c0968051217a210c42090c11f82416c49384431e8200cc32e904f0b3e42d285ec255215b000403e8e84a01b197c0e544b3814e12ca3fec45508d2433c7ab47298a9a1ff42f485730e5205741a845af81263f347f687050e0e156c32786430d9a40348528f750b5e14d440c8760a14b15342db8760a01b38ec3e087fd0ae63dd27bcc64f0c861d8272ac02d00a23952587c13300f915ce2bc85730bd1254e25a905c906b011c0e890f3215614d41808b0f21691a0649390c100f9139619481808127024c8068f7686a71974415409381260004742835309ca04e40998f6d1d4640647ab805511ce3d040198953091e3dd441a86809c7b0194856483580023a1401988e70092011c41a8f071da638e6334902292a7000474284e502723db40998ea31e8200cc1a990191eae239c092809312a601247838669106a417425a8514906b0004742803311ce015441a495380023a1427281391eda3d04019835320323d5c473805501261a0603d80011d0a139409c8f6d02663a8c7a0803306a640647ab88e7014604940498e3b10863f04801806719623c1c334895289cb000474290a51eae1a047a08f79214a3d5c34180011d0a01541a980931c7238f4019906500f2137c27284d91086) (q (ReplayFast.packedGroup 6 0x70c09181c5038e455c0145165a292071c0e18d7d0572048c6b45147a2ca451c6bd51678bce176c26a516585320a7c6e65163838e070c091515f838a071c8af51618e3235d28afc2330c8e00a28aec3e30819456e0e281c7143a00a225bd15b097612dc6b8515b9aea12f46f6515982861afa8abc1c3143e28744fa81031b1612f46b45155828a1afa8a5c1470d7d1ede1d683b90562179c0e285db038e1a4c01484230c8e194426a914b1af637ec706803922aa3734119825504da09bc1388ddf1ac238b4099847500aa19fc32e80792182249c35287b70e02204471d51559bf600e4323869303820a6450e89dd097202e470e91531c5a454412a82590d72124c6b051519bf619a414c80390846383450682771ac211748a8515392e6108c7068dfb08b6096c4558a1b141a221c04690c11ac2015403c514b8bb6179c26a914d053628748a9914b0bb6179c26a829b143a454c6b8803f084635cc33186470d260eb44028ec3215e095413b84550432351c44380552185454e331864708461a4c1d685db006e12f46f387171bee201476190af04aa09dc22a8d5322a301542bc514d8c8e453414f8a1d097a36fc1198271229f1c5c6fb514d9ada08cc138914b8e2e35e28a4c1c5038e284c0145147853635b28a2c1250d7d450e0e381c300fa01cc092811b1ad13fde2af8ff7188145061958230a27f08ec11e8fcca27b030c0e7513b89ea17bc06181cf10de44b2459c6730a9d227e30e8791035a16421a5c3df0696103444f88b2a2731b342f45137834a06ac01451358c161fd40de85f1104544ce2c985970a4e170a898c5270b66154287cc33321f144be14782c8a25b17bc261512b8e961d6c32a51298c16239c893d0370c4d449632586410ec1448e25084990d163f32473c3eb11cd44862f880b7223f3ef4313511d8a02182488dc5f1016e44667de8628a22f03ec28081e7222b21d4315511381ca077a887c5e30bbe1642886c1e7221321d431340b7878e02dc0e7510787ee101441051059e6a39dc22e8f44a20712cc2f450f98cee08da2b8c7690ae143de2978160a1eb019c12550f387e2186440650f18d421f2a41ec83d0f95083e1e1820f06ee0c5a877c67504651c2e325870aa1d31cbc4564fe981ee3fa2873c2ef06da0c42872c5ed0b52188a4a8c2310cee19d440248e78c16239a261c4a5098515c6290859f0ae120f641e8950a1bf1b444024fef8c223fba86ec3e51015401630a9004929f188c44e894ea15b036485650cf8512100c16450c98c2e0fc480250c58d1a1ad285fc6f5101942b60668028a14f0bcc19c50a58bbe134a843c4a5097d25664ac871ca0fb1a4c126501f80ce0b2280acf89101923a643988e8a00b1bcc4064fef8ed2202a7e4c2ab0cea08d27d8c21d1eee3dee3fd82ac9eef087419b4f758a4e163a4afc95f06993db625284ee9eaf019c0144f4181c20ac2792cfe709dd1eae34787aa9e0f168c3154ee587e2202c7c581e69da7237c2754ea38df62032742c80d11be13ba4cac3b50559255e1fa82c891df1de440548e78ed6202a452c113059121be44b886e911f23bc4b1485b882617a2413c18d0ec60d9a3dec67104611ca642d887a8b5f19a40e5437f8a7a00f47d890b4868b2a8454a8103151d0c9e33882bb808a08ca039c05100e5077609e888100f9024e0238189038207742f440018576407c00082751e490006473837f20fa024c1a2832705761a1c4ca80011d0a01ec4219003217d135e3b082f3214d0d160ed80671e820004742803308aa0c9c4ca81db068a3c1c33485791d46028c09f81db09ae024a2bcc1cb026641a226bc2c702390dfe7838345857609c480f432781260aec343901f03b60004742804f00a601547728f5704e237142428f071f9a42ac7b680a320090aee80f81db0126000474282bb009e014c02a8ee51eae1a4c16381571b8a3f342c08327028e128215dc2bb1eae3ddc1a28ed309ae024c34881db00d2113c6e2899500023a1424190ce868b0aec7ab80930d22076c034844f132a000474283451d4600b48618f7700023a1415d8f570af20d14751802d01261a440ed8069089e371480a8f07203e265445282c704da055c79283411f921c6c1be837f108e3db418082d51fde120c2d787f317490d167a090151e0e012c21181db00d2028c01481591dca024c7bb8691089e37140008e8500660d1442188471f823fbc447871b1ef63db43d490868af34054783804b03b60aec7ab806901261a447e68dc51eee38ec4ab8f250f821ef47ba8f7b090615e42d9867706663fcc85287290046193c209882709a13f264ca80011d0a01e48568fc892af407c80a826d1e0d22b60ad82fe911f405478383331eee024c34881db00d2113c80f82c704da16bc79242bb80023a1486282ba904f22b411b42bb80023a147bb84690cfe107480a8f07203e26540ed80932192210c42090c120b6027c4938443104e10d47ba82bb00ce0b1c13690d71e4a0d044a28f7b03b6255c0f0888e92af267c0918b490136255a15dc1db01260aec1a090d780ce3efa15dd0151e0e00047428f7708d24324420905b0cfe209c21a8f75088611048608927013e210c20e901f132a076c04986e900ce09b479289451ef60aec447d0f103323b4c0a9854d1fe50aee15b80f703c2097c0c883ed024621ec04d888f1052) (ReplayFast.packedGroup 6 0x438c2d785351aca353c196804b031119ee32e81c50382099433d86a503a6248c4938fc1200643048a18d471a9600e42d790b521c6353c29a8d6500960ccc0c4467b84ca19e433d867d229a210c8a49143217545367e09110a28700cc5879142a293358c8a3cb0f1af9444633e867b0cf241146b190bb8b12359a822c7a91c871fec71f85891c854066363906c9db71fec7084cd5829e0242664c42309392e0e2c88fcc920719f43da86a491c300ec45c48c5838a070c2c081b290c707140e081828cc3105c10041458fd6051225dc1c5038e44420a2c66d091e1ad2039c7eb0d6900260a2802b075a0ee415885e70bb600246bd84d51bf601cc6b080450086451c6e68da90976198404487e51c3a124c2488e2d1c4e14f45c147e5826e12e457046619c1a19846ca91551c3a12e422b8cd28cc319647068e1d08ae136c66a44bb80120eb41dc82b1028a37ec0398d61008a451c2ed85e709aa35ec25d86611b2a04a43bd8089090e2b8425c8e1c8cc3071c0e18dc50112046a25dc0091c6a4534004814500e635840228dcd1bf635ec330802b10be12ea330c3b90766095412d8e2d0d1a093c24688e1059112ee2d788871182240432c8e1c80e700241d683b9056205146fd8d7b005612ec6e6804b00e638b4330916b0e2638d2330c009075a0ee415881451bf600ac6bd84bb1b9a012c0398e2d08ea099c32e8da91b2a014472a8b17108621048608e271f82416c49388fd216a387429a87131c6a198435287ad0e323834221855b0b7d1c66241877a8cc319f433f8e3b1c1a15fc241844c80e737ec25d8dcd0cc201cc22a845d1ff23832330c67104aa098c1188ddf0d1a1c6412840739bf612ec6e686711b5201cc42188471f8240444a18e3704e21a34118914104a20c046ef851786820df43d686b680e704cc03984b700f2389c6dc805510c6383225dc13304b216bc44390c10a2e38b425d8e0d00aa117403c451784b216bc44390c108ea39543898d9522d638d225dc2590b5e221c46090c110be39544808d952032387225bc05300e901ce587807308ce11e423e8d951c1a387480c8e2c801305141d683b90562179c2ed9149001212ec14f87e509aa145c04489030cc237b425b813715c11986249914e8a2f176c2f384d509760a7c330814f0a2d200e04e812901911f960a2914900120eb41dc82b10976179c2ed8d53097a13540a2914900120eb41dc82b1100612ea331c25504ae096c6a890451abd19660e081c3029e07fa25dc5e70bb6351c022804309aa451c38b8d7909761964330c4b7170919663438493215d12ee6b58d6d1ae20eb42ed83b70bca35fc19e855719910b1633787e50d6900268a48145005600241628d730d2219846bc865904ce198c25d88871fda430422a91428cc7099c015804b1ae235ac4628d750272198a462c47504ce1a447f684831aee2314461884b2285198e6b884751aea3b6c461884b00f9198600482c51ae63fec8b042c5801245240a2916b1ad21c5c6bc868722a60b1422e8d70858b00ac09687171af2015403c88431f82400c3308271058919866b6866309750b16015804b1ae235ac330905d058a250c25b8d77217635fa8a9cd79075a0ee4158825504b2098c6b68d6f04a219c41188719870a1ada25dd147043235b2004d149001212ec38c91530e2e45be8b58d92a2db11746fb51538e2e37dc099845d1ded1c6638c87171c151c663488fed08aa1c648a587171b251c660998ef7229d12ee00487190e2e386a004c4bb2292051400485db075a20120e5ce0908e6379a004c2590cc6072c44390c111062144099829f0056454c064800900e9459e8b38e0708f238228b3c46308ce385a8a9c02b097a198c34384b7215e096422a84850af201546f34ec38efa01e225dd149028a0eb41dc82b1076e12ec1b4916722a6012c33887bd1d860ce28a9c8f71b0e02748a95167a29209c48b3916b838e070c8b4c2c70245459e25d8133053e05140158d87013a459c131802b00e5454e1318133053e00ac8a99167908620c406484bd1b7d12ee25d827104ea36f225dd1490d0e04cc14f83ad07720ac447b8251097619c43de86b708a20e1422a8d891baa3bde25e8ef6897723dc03883ad07720ac42f085e51b7a0abc1a18daf1ba612ec8228dc90b22158c5c544bb875a0ee415885e70bb6134c0a8800309762b828b2c3b70bca0d0c8a087329993150c1868cc8a2b70d5485950bb891e42ea8abc60d2219454e09991470056179c2f085db0bca01cc03a8d8700aa241480c84d3000612ec5c25151828e04628a4c3ad07720ac42f385db09aa1c3c6fe89031af92efe346824e8f6f2efc5874145875a0ee415887b7028a457c8a49151053e454a8a8ce3504e245363898e2ca2930eb41dc82b1038e071401485db0bce13543db81c10766456c4ee914d1af638d46fd80b9097225cc70e91512292051c16451518572051c6ca514d875a0ee415885db0bce071c0e2814509aa00a4106914c828b1edc1d683b9056207141d981c722ce451c8ad9157059200a40a284b722a2454e3878d7ca2a307044ee80b9028e25ca0a2d147038227746bd8dcd1bf602e405f84b912e6454c70e8e2d028a454412c8d60a2af451c0e281c7038645248b291571c6a373415c80371b2a046401481250c9a454c1278e2d04aa45428abd149038e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c71286750d8e0edc2f28e331c26382c2118691209e1952709c05520c60d8a45ec6930e32382c02a8133005a384c71988bd04aa098c6ee884911c236da45ec68500aa07140e180791082416c45c8357117a36da709c7191c161f5c76d8e13080e20444104edb84aa098c1a18ddc9c270154099802d00f20a5c42282b711220baa6cdc009075a0ee41558d9b0d0e00243638db190321c026cdc6870cea332613886b691e3048c00486c7075a0ee4155867508f6071c0e28d531abe1a1c7fd88f11ab6332401486550096087c6a586b70a7a1eb46ad8d5504a223dc3c48d491ace01647fb4cc991e23fec3438675003609c412887fd0d6e0e143ea81c50bc20ecc1db85e503862c3e2c681b383660d9a478c48f08a111ee22a877b08f635546a98d5f08b21a1c35a87eb1ab511ee22a847b08ba11cc7058e090b771a1c039447b88aa379c6fb84670d0e1ad43f58df08247048c2dd847b118b11543bd865b08fa11d423488f08cb7355422d8d5288f7048c32d847508f637b232dcd5708da354a2ddc1230c6e11d4299c7131bf9062634c85328247062409182670b76231401681330cb62c3c33e867f00aa01e4421884121823f0482d892706ae2b342ad87131bfa197485a86a50a6a432a587c65b031216ec56684831fd5067e6d58dbb02aa067c1a08252959b1c4c714489980a2014c6c884531b0919f63898e0e8cb706242dd865b11e2048c462800904ce226438c86930cba1b1c38285891c2619f447e90c1124e1a943d78eda91fb39541638d8c9133062444c865b0d363824664877a91e337c438c8de68cb7002409181890b762314099802d04ce19fc02a80791082430482d892706ae156c47888fd0cb619ea47ec67f038a070c35287ad11f2380c45c81b31b6123c609181890b7623140998267005a19fc02a80791082416c1ab855b2182249c4218fc108761a6c32e90b520ba1a9429a84b52196127428948c584ce00243688d771ae200cc3898d7d0e3223144788d730cfe0154831835691e300cc2798719118a23c46b948998b7613cc0918267031200243688713113235dc6b68d7d00621c646b9867f00aa231403c884120b60d5c6b888f180aa19fc69f82670376419403c860f108645ac7e08d6909c20d4a44cc7130b76048c1338189001200b40998899161e19fc02a90c700f2373c42090c120b6249c1ab855b1b7e197435287ad0ff623e46e887af11e1226613385e70bc2176c2f288fd0e3222646e790c700a2051c80448fd959a3722462c1250d7e20ca2ddc5bb0e3635d22ddc1231196099c0c4869b005a231424d871b1c2e381c6f6867f00aa197403c8843108243047e0905b124e42d41ab90a90a6a156c3d685ba918b366c0048123005a232c133818908463bf47df88c510863f0447e871b1bda250c3fd8e209f7f1c6c70b4efd8e361c4c70f4d9b8246232c13381891b362c3c5d6900d0e262b3444390c10e36231470f4d9b805a099c0e381c30cfe015483290c7000604d426d8dcf22d2361a587c2670d36179c2f085db0bca2414863871300a2014c7078d8d1b6623dc7df835505012b3613390c70e260144714916b1b2123f60e281c70052012c6d188fd1b3d23160168e5500f2014c462916b1b09232e09c81331ae9226635f848307720eb41d983b7059220cc5668ae90d32094c22684530afe0d9c136838705562c041658ade906704b40998d688247048c31bc7131ac516c604e812909d216c2091c1891ab60024363812304aa09946a8869304a223dc1a18849068235246b38d4d00ae0c7438c8d550ad622e446587011066201c3508636824700240c48d5b063a071c0e187191aaa19fc3478d671132366c0918d4900b22c3a6cdcb0f00b20b1c6a44b0f838a070c45c84431a9a22f62ad81b2913322644938efd0f691a3e34785888f6f096c806431d8e36355a0c4c1891aa600241338b0f1ae21edc389871b1bfa37b43638d9b1082416c40988bd1bce1a447e685890e02156c70188070cfa0c7448148bd8cfe0d8c45e83571c0637fc2ad89549993002433a86c7076e1794664849d0d2219542c4904f8ff61cca6cdce552296362a3dbc2670f6d2c3e00487bb0cf523c61338d811ba6431c38980511c8245ac6cd435986b206c233dc7fb1bfd062600481890f761ed4133867a8f6b1fec6b2467b801206243da87bb0f5a1664019867b0e262c3c88588f11c21411634986971c812c3e85586910d2a3902478c5e10bca383c70988110e4e23c233dc0330f6a1eec32e88431f8242d4389859f0cf619e4822467b8e262c3c420905b06ae19ec76d4b0f8ff638fa33dc6910e26210c7e0904486af015422141898312099c1ab884321823f044939111209d0d5e0c482670cf619745878fc112461c4c8278903215219e46f190ab1ae6383c7098e5506ae435c6c650ab8b3217842f281c71f9a44042c88e411b0242ac72a8d9aa20316248a34de39bc216246f14b0f84ce00cc32e888b216a438c29a9101161e35ba880cb0f038235ac8808d7ea29307140e0804b0305062633d8d471aa200e40c4825504b6353c8a4888b21c6352c85e8d64a2930d0c6b3867d0b3217842f288bb20b61c4c6b18693109235342c884351f9a35520c4c1890cfa359c1a1826d1a9e403444388c12221062601c865d038a070435281d31246352c7e09003216a) (ReplayFast.packedGroup 6 0x294a0b3c135164101de026800902460e24219866d0bce176c267807704e22db4131827b1bad01de026802d1196015401d804d00ee232c0918389086600240b3826304e2179c02685db099e32cc27f8cb482cf09c40b3866d04f71a3422886b70fe212620b3c055005a37546e18fc110624174401862f1b12110447b84d91bc101de016804d0012048c1c484330cda179c2ed8295053201dc42188411f82416c4808a53099e1ec45c1825504f6375c02a816697071c546fe877d1bc2250c8a08e3e94a7179c2f085db0bca24146de805504ea0abc1a18daf1172374a480c07710860a6414a802d009a002409183890866098c4808a53026a059c590cdcf0a9741643d84167826a10747e08295005a179c0e085db099e1ec46fe905d0c6a199471f854b1b5609c40b34a539f820a6414a85e70382176c6e084cf1bce106c82e86350cca38442a582711b42059e60f80b102cd2406131804d02460e2421985e70bb601546e08271099e2db203bc04d1196048c1c4843300ee01540298db3055e375c131807c80ef00b402688cb00ed1df66e78de1082236aa219c5e7038a07042ed81c71af2357c70d8e0b005a232c231841d00aa24043be82991b96133c24d8df7187a294c52a80b10052012c6d38dc302cf3f04414816708651df66bc8d5f1c36382c465890100aa118c01685e7038a07042ed81c71642372c267849b1bee30f46698a550052012c1138da71a0e05b403b877d08652c86480805508c600b40e381c304b204d403c8e2f108620c440191691b25240625c8df68713013409183891c36240438a8e2e9203013409183891abe232c70d8d79038e07142118029005600242f385db099e37dc25c82311b96240447b8151153d24063638675043e1b9a118c46f046223c21c4c04d00120ee41d6866d07121b1c48082710556416437349018cda108c363906d076e179449f8ee70f121f9e3a187328fbf09d43f34389801219b402685e10bca1f7c13a9039200e0d0c2c8912307111f7e42f8b831ff212240e381c5084600a401580090fbe35bc6b88d7704c6450c4218fc121c61fec6bf47df97063fe424480090cda071c0e28423005200ac34c804d120237b46ec8e1704c6450c4218fc12006438c4788e2100061f7c664490197063fe424481c7038a108c01489010e2a37f2480c9010e2a38a2480c4b900561c546f082632286210c7e089011642373c0258daa970701346ab8ae78e2a358a3f3c66d076e17943638ee70caa1f9c3ee8732889f1c546f642319f6e2402026c123009a35e46af823115ce108c0e281c70d3200a40258df71b9609642d788872182113c8a58d92889f113c72a4ae7824601346af82311fd6369c2f085e509062b9c12a82631db6377434c903917052b9e6bc84551bee04cc016807d10863f044a18cd11c6108c6091804d04620ee41d98e0b15ce418a865c2631bb942ae8ad8db6a0c7048c0268d5f046238bc6bc81c7038637dc22e85b122a2364a026c68d22960ee411883b30592093c1dc83ad009a09c41554c419ae235cc6bb87a9188235fc3e78d80961f00b40198d70809b08c41dc83b3009a2b9e8a582c8809b01340048ae70cda3fec0e285e107660edc2f281c30d1a093c13a82530d6a1f543f58b0e95cf14443614ad795ae2b7616a82cf15b91b0e0e081c303fd0136004866d0dce192402687ed0d852b5e56b82df15cd0136004866d110601326ccce111c7e102c6cc404d8012176c1d68cd1038e071433686e70ca200a40e083b70bca013419b90ab091e418a855c3ad076e334419b8009038e071433686e70ca200a402685db0c9207042f286b50fd6418e2a78184a01b3efc6b78dd71baa36f402a86690af13efe12c82631b7933463fd80089603360470188f11ba51c263848cd105c22c0277ec4e91ff6355258ec5110d7d22f61858cee91070eb41db868d04e21adc3de915f04a21d4c0258833870a0ce223dc7ed0d6d08c600486c7117a11ec336807f096a08c458e82551066351c6a78d53053216bc01b888310a2200c8b58d4890670024363866d04623fec34388fd1066115435a87eb0397072c233845d1be123f6018802d1ad920ce0e381c3001219b403f86c7163a3bf4288811b04aa08c425a88fd00aa20cc6df8d7102660a6403c8d8b108620c44014b1d8d0e36c435b483391fa015400486c70cda01fc11884b5038e070c12a8efd091e1444359811b106601e442188411f82416c82e84330c5e19a429a83571b92156c2cf8b1c9dfb0024363866d0d0e36c435a42318d0e08c247ec0090cda01fc25a86c71ff61a1c6f38d7311fa230c82e86691b8208c6138823091fb212c44488f11b8208c412a88fd1caa458c6c648f184b216ba23dc009117a048c6bc8d5f1bee00b409988f108f6372c2d7888721821dec72a916e8ef7115422e877b1c1511ee6af867508f63bf4028916e9dfb19d403f84b511e237dc03c88431f8241743328d9b8ff638c22a5c04b21f108c61db85e522be08c400d912b0caa152c39948f18d8e095412c82631b963774349867522be459400d8654917b002409183b9075a0a54155867508f623c46cd8d791bee00b409988bd1c4a3bf412a82631db63774719869311ee09444248d93068236dc028856300ee210c4208fc1013e438c1988e31217a369a77ec2950cea11ec45e8133005a)) (q (ReplayFast.packedGroup 6 0x13543f88711100621343bf8635040e41743f28d4e8e230a5438847f1917622fc3bf8851040e03246a7829521dd001604e804f002a00140aa8d4b10c6153429a8d531aca199421c88bb117e214c4288105031e06445b38bc705b616cc41688028fcb114432d8d5e8fb703dc13d87899aae05447cc4679973a13a46b186931a8e0ee41d682970562358414f8b7a8873354c85a843908aa20b225dc03b00d635342b085990bc2179421d858f1a8e0ee41d681c309760adc15c8d631f4e0ac46b0829f18c6040c66e454b8d8e1a4c1d983b70cda1f7c773906d0f120d9a25dc03b00d635342cc85e10bca10ec2c784bb0a9615846a383b9075a0ac46b0829f1715152e1dc80f707660b2401d823b00d6351c02780150cf2152c388c29921de353a2a5cd5308b235342b085990bc2179421d858f19ae152c3d8849c8cf30ee407b83b305921b1c01d82490476005401083ad076e1794155867520da08d489586598b121cca2a5c4b51aa600e422c8803109a214482d88bf125a110a25dc03b00d635342b085990bc2179421d858f0976358c2748cf489771a4c6a3827b097611646a944e58f16163225dcd5309730a5c77b8d60860f07140e0802f11fa13946b5427b824a1b0a139c061007508c61188c6901fa31fa118c0f9174104d6118813508b611c470442319bce37dc2328df0826b04d4705403b80761964026413588b23892026c03b001204d413d804d1c3609dc33c404d807609ec6f681350d2600240e285e10bb617940e3827304a2013433a8045046a00a42118e07133209946ec8343109240f419483851c4636d42cb8e211b46155c2b587af0a8634e2026c27b1aea04d413988f71b1e04a401d8ded00121b1c2f385db099e0ee41d681c10bca0aac2a5800304b6013464980430462324421486e7192e19cc2ab4273807609ec6ba8009026a1b1c2f385db099e0ee40e283ad038e09cc13782ab0a960c1c01486470dcd0c1e0018dd9075a07041db8043010e368c19a8b85060e308c05c8ad884f7179c2ed803b099e0ee40e283ad0382071c25d81370e22095413b826f055612e42118029010e022c13d87db08da06cc54947db9bee372c14c87e489731c6c6fb8dcb1c1612e401c82990cd2086422b87779f6e4172388c71b0012179c2ed803b099e04d433c88f7097604dc1dc81c5075a071c6fb84b90e22108c01480450556372c14c8b848e23364c6fb81c5038e382c22b84db14ba347c5858089005119e634986c70cf112ee09a869300121b1c25d871b1af219e66d88ee6897700ec13b87f0826b1ddc09a8d79089f1c4c6be413580761ddc227826f09761f6c2f3803b0bb6133c3bb844f075a0ee413782ab097619e409b80091196021c09a8ae28cf307140e384230d3200a40458fec889f1ddc22784bb9c3e1c4c70d444f80760ee41d981c70386113c02284bb0cf1113e01d87770e22179c2ed84cf00120ee41d682ab1196238434c87f1089e1f940448fec889f113c6fe48e18bce176c267813519b2325447084b91ada096c6bc48e19bee096c6df4135826a238425c87e50112334c22b846d1c1523866f384d91bf9232e0e281c7005220c632386510dcd1c4614a88310e22152a418c04522bd1fc638d8d788e231f6c6bc87111af91f6e14c87151b9d1dde01d83b90766071c0e182770d1a19e612782c90286046a2a5cd750532000a0d9c1b31ae110ce2f385e10bb617946b9829912090e26363877684f72c1455980c315bd08c60458089155a2b3c0618ac883670a646df4123808a00a2026c1c5038e2834014403b809a00ec6ab83891c0e015458788cb1aea048c219827b0366000c118845d1bd908c62bc86691bd906ce0268123071210cc01d8d571c0e232c587827b0d1a08c470f868300aa002433682711bda094422e80791082416c1ab855b0a9606cc15a8db5086a385c2ddc7db0d6d06ce0e283b3076e070c0d9454b855e0d0c6da88b91c4509ee02a825504c6376415783431bda36d4711845d11c108c6026803b1aae00240918389086619b4118825504b2098c001827b1bb108c600486c7024601341c484330d0e1c1401d8d5711960ee41d682c702a2152c15582711521059e6f384d909b637f46c586c70d0e0b1c382403b8076059c58784f7046104d609a8d728463059c1c482311ae6118c02688cb001216ec33c86830d0a35f42c48d808b7701544904231824601341c48433007612e425a8009077207141d681c70e2a141c6fe86c70d0e1ec438082ab10323b9c5388fd682cf00ec6a384b91aa500ee0048123009a0e2421985e70bb600ec0b38d4f099e2b9c343866d04621b1c1db85e509fe1fec2c4873314ca1952118c7b11aaa071c0e28d5308ae347c52e84990052087c3f58ee682cf0eb41dc820d055600ec6a382990012048c02683890866152c6aa8d6309b2416466c40778cda16ea01dc009024601341c484330cda00ec22a846322ce1c542dd8e0e80770134465800902460e24219866d007635cc03b825504b2098c6b6827b1add04d626c8d7c80ef01545878d7100f2210c7e0905d0e2a18bc6be906509b645ac6b4403b824601341c484330012179c1dc83ad0bb600b401d820d04b208c415584cf1bce1ec409a8dfc807700b402688cb02460e2421980090bce0ee41d685e10bb6179403b82ab120a01540b382630076) (q (ReplayFast.packedGroup 6 0x110c2dd821b0c1e1294290873d104a20ac47180b50a9205a441440779bf600046e68669007e097422a803d10863f0485a85351082416c80180091c1a01c4713849d0f520d8c71b8e3b0cde1f3c34487270d6e1d8412a895a807b1b0c09280091c1a01546fd80011b9a00fc12e845504b201e2004cdfb0002373401f825d08aa048c70e84851c5a0984004807b007a36a40008dcd0246387412e84851c5a09846fd8669007e11540e088431f82400c46c4009807a36a4211804f0256011c004403d800237340918e1d04ba121471682610906389c6fd8669007e11548118b171186013c028884b1b2a451403e4001800200540248008800300f47168077000209c485e4001807a38b4138825d08aa00f471681231c3a123c71384851c1a124c6b0805500ee36a46fd853d000219c411a832b1bbe074c8178e3a83a71ee47fb40018f5a1f3c7fb800080ef048c70e825d007a38b42498d61090a383402a8dfb091e389c3388455075a0edc71b87a91176230c82d884b06c638ec34481d31b522ecc12a823500ee0ce20e9c25d0246387424785e50bb6153c8a4403d84ba048c70e85db0bca19846b08491056a153c8a481231c3a09743308d610922389c15a8e370f7637ec29d85e50bb6153c2438e0d0cfe197422a81c5075a0edc0e381c31b5200f481181d31176095482d84351b72017c0148647150208d419c838503610ad612e81231c3a19846b084871c1a19fc2488e271bf6197422a903d1bbe1f0433c8da903a60dfc12a855f0ac238ec15a8db88cf307140e08333030119863308e0d0cc7108c095466184ce015433f8dfb0066197412e84550cc202bc33181271caa419442090c109d2416c4938e3506ae1a942ad87ad001201ac6dc88f911720002331c0af0e21198612e81231c3a07040e38d7b0cc236540a080ed00ce2c72330cdfb04ba11540918d43037604b4208c055006601e483288431082139c2708fc120b620ac1ab425d824638742f385db0a36144c0a684d483b70ee41d681c1038e03b40788049055904be22e8440825707140e3806f0051048e2088d95024637340958d7b09e6179c1dc83ad0382176c0e38dfb099a00fc0ed8e0d09b6115c15680f3026219e400a8d61025e09646ef90650cfe1a147168e3b04ea0d0a097c4111b2a04bc6fd81db1c1a115c02c81231b9a19a427985db0bce13340958d7b0382071c12e81dd0b7636a414a804701e5076e0918dcd1bf619a427985db0bce13342088d95025635ec0e081c703b6049433c8d6108de014433185bb052a03cc0238da903ba377c0e081c30cc119e61dc83ad0382071c02082ad01e5198e12a81230cc637320edc4f30bb6179c2668dfb082236540918dcd025635ec0ed9083052a01046b0812f08de01442dd82550cc7098412e8e2d0cf2377a2ddc669007e41a410c4411824604ac6bd84f307720eb4156813f03b7179c0e085db099a03c2091c1db082235840308123084637ec22b8e0c8823198c0edc12b1af601240ed804f00ce01840378d951ac2383426d812f0e3e1e2433887fd0d1a19c42798d951ac204bc70684db1bf610446ef826320f232b471d85bb093110460198411065636a471b893112851e266b08e2d04ce383426d84f3093632b2134c26900f91c7e12a82711c5a19fc83b41db825635ec02484f3038a071c01484231c1a1c7c6ca84db14b2076c13782710935076e0e381c5025635ec02480290bce108c2798e0d1b2a136c2ed84cd210628440a48d6104c6377c1a181db0f120abc24d4789884638342f085e50b2e36e42b58a6e8e3f04ac6bd804909e6176c2f384cd027e420a095c0af02561c466ca84b980ce00ea091c1c5038e048a095c12b1ac202bc0308008825704ac07b84f30bce176c05784d307720eb40e0807100760ac40a8806f0972383233cc2af0d1a17842f2806f06863fb47e684890b21198e2378dfa8973136c25c465b8c32079a31acf910819152e21c84dd09b6383a25dc06f164512e655a8ae301862c2a21cc5e70bc2176c2f28d8f201213646c6421784f62a42002c03b000a019c6a440778fba1ada002c03b000a01bc6aa4037863a357a002c0f704f61e2421c80050572358c34982b70976356c21d841d1a8e027413d803704e2357c21d8d530cb612e201bc693007601ac6a68d47009e00542f383b9075a176c1db82ab1a9e0a6401b82171a96152c6a88281091e354c16280771aca0cdc6b084d5061212f4663454b84aa07140e082750306357c29a865b1db2354a10bc0370532081c12a81550efe21fc3db82171abe09d46a84439800a12ec6ad8d4707720eb40e184390556353c14c854b0cc631640818c948a97351c6a78299075a0ee415580f704f6355c0a884db15c510e600282b91ac60adc83e84391abe0d04349803b00d6353421d8d4704f600846a9865b1dee358436386750e0641b4403871f0f2a23546b34439807601ac00a802107720eb481d854b056100166a38d53007200ec13d8d470976356c0358d4d0cf208ec1dc80f707660b243ed804f0d86092400a80210872144400244399aa6144c22a848f1dee357c6b0865d0d8e18d443f88bb0f6e10e46a785350cea218c11a8d4b2256250c6b24635a0b622e485d40059aa600ec13d8d47087612ec6ad806b1a9a19e411d82450fb6013c002841d013a00542f385db096a) (ReplayFast.packedGroup 6 0x12ec0ab828106aa1a6415a806f0e262b3470f819f0906156c226412f81ee1c4c09742b580a222646c7412f8bce17842ed85e5201204bc70f4207827e070c83f41bb805a0ad40dd802b006600c438d80010382071c19480f3055236fa0ddc071007a00040e081c7040e1c6c0dd812501da02d4075837f052a0aa4461843303ad06ee38d8207007a00041a9805500f2210c7e081bb06ff12d41bf8328837700f402a80791086400c7e08001015e07040e380f3052a0aa445581bb1b7d0d4e01e80010382071c70384cb016a05040798d8d052a0aa40288dc100f22204455430d80a20c3409f8d8c840f0004363803d002a10d410384b501b60d4c7e0837f0e360ca221ac049002a02bc038803d0bce17842ed85e5052a03641a98fc1200622ac4828dbf037604b409c8d872296075a1a9c537061b071c0e1805500a236341638118840f012402380af007a07040e180f1024a081c421807900aa014c6f38da11b8236cc32e81dd22b6375a103c03d0002400c1038d9f1b7e197c10d86e7061a19cc6ff42079f8200040dd8da11286384433986e68377197420d803d0376015433f807920ca210482d844306a61fdc3fc8d41040e245a219c88911550ad601682b5024a00042f385e10bb6179409681390e26402470f80b5002a1afa15ac02d056a19f4057803d0376015433f906500f2210c4208fc120b6110c3898d4506a637f2208c29501e50d4e307865d0e364174252882a8653132c6f642b5806614ca097c1410d7d01de15480f2805b00ec03382b500ee00b40978e0a84d30ca410bc3b70bca413a097c0010cea00ec00a8021076e17941a9867c805b01dc01d804f002a09ec01e821708d219fc097802d00f2419442090c120b6249c20882690e26365a134c06b1b0a1ba41344411807601ac0008675002a00841db85e509d209a46dd83538d8e1a4c83687050e0208ec11a912b10221cca134c67f009e110c2ad88b904d241140008dfd0b12380a134d0450cfe000433a8015004200f41db85e50cba42a43d682691bc609b411a832b06a61ccc80c8e4086a723e412e4269a08a00f400089451c8504be33f8469007a06ec69f8d69025e210c4208fc120b6110422184e109ce136c58783531ae104be09782691add0dfe32e905c842f00ec10b806b1b6d085e6c98d79007609ec10b43298d8e20443814217865216c47178693009e085a1b1c23b0e09085e000802d007a01e4420905b117216247194077856a00ec027827b007a070c83788fd06c601e442188412006416c10b841d00ee0adc122806b04760dfc6e58d791b2636dc103857905320274414862f18b20644221437f883a09ec01d804f007a23f403c884110a6416c33f844306fe361c6b68daf013a04140c88197141e1dfa1bfc27b0076013c32f803d0cfe06ec863871b1a7e35a42088d70842f382c21988ab1b8101de01d8077048609ec027803d11fa0ad41b180791082416c1bf8217060e431c227437f807609ec027803d11fa0ad41b180791086400c6e58d790b5e37da1b1c3291c1611d46f3432988d245b2183cd870816373a0d9c4e920c901de03882b500ee41bc13d803d03820c1c5658c1d191e0f1c21981b308ba326c2888ca3193a44ec64f4307a0de0b3c5b04077807a01da15ac06f0075085e14b8000825f01e472a830680ef054410b403d8002095415a803d0652074c01d806f04aa0ad401e83290cea074c01d8015068608d4195806700d600841dc85e1076617941338e0b1b6e364c1b1812f04ba0b2471785971c660ae403b43639c1619d41db85e509d238bc36386930cb241b2194c26704b2372a01ec2b5007a09540028d5f03a6096c6a7412f8d8e0ad412a83b70bca1a4c1a1884904ce09647058d931b6e372c20e8055025a19d40e9803b1af2008400a802d013a41b411a83290656369c399815521a60adc0838855216e20a4464863b025e37da1a1c26721950ad612a866d056a074c01d802106861a241b186c7204e3b9a1b1c255056a074c01e800506c60dfc1318de086ff00f412a82b503a600141b1803b00de157c23d8067086a13a41bf455f84c6375a23dc45508a110d61318d8886ff1a0c01e8255056a074c002836306fe00b401d804f04f624821bfc2631add0d8e1a1868904aa09821a1c34304aa0ad40e9806b00750d0e346825504c20d0a1acc3b90766019c164824c8687095433682b503a600ec00a823500420ee41d983b70bca0d9c46b8067049a0b2436386550e8e1cca0e9c04903a50ad601e82550d1a0ad46a7825704c2354215ac2551f7e1a34130c66d08f509761dc83b321a6407c1a141d38cea0aa411941698106048e0a4803a816b132c841403d807a013600a8041007500f6030803d04aa023c0a4804c80ef15ac67a403d829e0954004c061011d00060918e1d04ba00046e680091ac2124c716825b04ba048c70e80091ac2121c70684931c5a19fc2488e271bf600046e6866908aa07140e1803d11763f0482d8923086a240c8548db91c761f0402f83591bbd00f612e81231c3a00246b084911c4e37ec0008dcd0cd200fc22a81c5038242d481185351b52010c0c140099bf600046e68669007e081c20d825d08aa048c70e8d430376002470680550d86049401e8843108243047e0900320b6249c85a905d0be601dc2cc848f1c5a19fc13090a920ca)))) (q (q (ReplayFast.packedGroup 6 0xd041c287ad06fa375a02dc03d000207040e384cb016a050407981251b1a0aa4028805b1b81059e09e81b31c0e059c0d9813d000200b40c4819b1b82014c01e8de71c0e04e402d804f0619016e018807910863f040e081c70b76016c81841b38846014c095418980a600ec010812b00a604f401d8189000200b4038806704f60ee41d98d8d02a20514707854b05923bfa0c4c0210256381a0b3c7151c1d04f609e8b0f027a00c40198dbf0002066c0164077806200cc0e081c7161e36fc2658076827b0154029803d000207040e3813d02ce062426580b5028203cc0928295055201e4420905b060e16ec6c5840b1bf906260b3813d00aa10ec029802d007a00040cd81b3031201e4420905b060e075c21c854b0816387a0ebc055007a01e44218fc10382071c83282070d060a5407984b5206237f20d9c1c300ce09a20cdc27103a5062609c835282cf00b434380010d8e04f402a80530cda01c401e81c1038e06240cf81b3024a01e44218fc103ba41b410b80f3110612d42658167206241746c381d70c5e0ad20b3c055007a01e4420905b000210ec6f6816720ca10fc52c8a110d0a156c359819b1c05085e0008053027a06cc14a82a90dca0534092802d00e2085c6c381d709b629742838a70842f015401e80791086400c21d8001043216ec3178ded02ce41920eec00100a604fc0d9c1c1038e03b437280ea833f008432a41898d0e062209ec001005a04f40a2c03b0cda1a1c01086c70caa0edc2f281451dce1f9c336868700421b1c81341458d0e1b1c1b1803a827b04f402a803d04f601e442390111082416c421803b083a014c000802d0cda179c1dc85e10766176c2f284b905921a3403581450c5e18ec3418d7d201236ec2bc809d060e20a413887fd02aa093418085170ef9051602a80791082416c2f385e10bb617948328443028a40246dd84db0ac2387c2478e28828b13642748d8f1b0a123c2b08d90827b0004016803b027a00f413d866d09721a3402a80791082416c22883071086400c7e0843b0d721ad413a900d1df6366416287cf18822c042d78e131be104f6010866d0d8e1a1c32a86b50e020edc2f28785215e1cca03dd05d1f6e086202dc4b50821014e00a803b0092011c015802d007a00041dc83b300a61a34130807d028a0b24127827503ba015410b819f00b601ec09e884120b60c1a02dcdfd1b1604b402d419f802a00ec023802b1b56067c6c186830365085e6f08d890d06085a09ec13d2186221a0eecde71b4237046c68dd70cd204b40ee4269827e41fa103c8431082400c82d84410c5e1a0c10c8dce828b0054103803a80fb1a340e5814500f90986016868d0036000433686c7031241b210bc12d036506262c4821680fb01f422e846f1c0d01f66f384631bd901d600d866d0d8e09a432a4053805a00547fd8053005a1a2c00a803b0092011c01e800100ea01f409c818904ea098203ec02d002a00ec024805300ea00ac01e82af04ba0cc403e88431f82400c1bf8dd51c7236f21bfc01500760124015800106fe36fc4a187fb1ba10dfe01e8001027a3bec33d43319be237246ed866903b904f6334813c86532a5c0b68a8c84bb179400a868b003600042f0825c855f014c194425d84ea0abc3ef825d0b223f2a194c015007601240238d9d1b3e19a46d1802b005a00f4000807d10863f048019031043212d414a87b1002a00ec02387151b5506ee00a8ff8831337b46d180031bb23f7c70b4075802a1022029c01510be00b60298455005a11a423a8de70cc600547f5402d80a600b4000803d1bee11bc70d8075025f053405a407588e638942378e1b08ba382c019845507720ecc00a804706521dec6d381891b260b2402880751082027c34c844d02ae114c2ad8341066236da03fc0490051014e03f802d1bee00f40e1812f084604ac03780470092369c6e58669065207740dd8ddd00a642aa194c125025a1afc6c941bb80fe00b46fb812f084604ac0238da7006600f4000807910863f044a18d9a825f37dc019803d000207040e38e0b00aa06ec6e582a9009203cc075812f096a132c03c8e1b10863f0482e813f0c5e364c15ac4db20c906ee02a8df7038606ec00a80471b4e0ad4092812d20fe364a15ac66900aa00cc01e8001038601e40ee8843108237747e0900320b642d44a19023043614d47188e25060219cc3f487610e4e38cc45c90aa837737dc3348033007a00040e081c7025e01e42dd8843052a3f044a980f2825f049409c80b51c3501fe0dd842300fe00ac095407f8e3606ec016812f056a01bc0008329084600f4095916b008e01246c58d9f1b7e0144096807910861cac801807f1bfd0ad6097853283fb04b403c412f8e3606ec211802d0256012409782b5024a01bc03883b903820ecc0e186bf059212ec0ab8281070e07f215ac42302560124023806f22d6067c15a8353825a363a15ac125007a00040e084cb0e3203c414a812d1b0e1aec6c8419f825a360a097c02d0376108c09580470d3201bc32e871b007a0004340812f1b461c4c6d587191b4a240c2c48dac825f00f40dd8423025600b4024806f0e36000403e884310823f04801809f06fe250c445812f0d8e067c0018e21115619cc833419f807a000438c8dc91c5601fe4558673052a01fa097c06f084604ac024804700e20ee41d9812f0592) (q (ReplayFast.packedGroup 6 0x59a3fcc5db21be00021bfc3d106fe0cd23fbc21d02dd183e37f86fd0c1d142e2858d2a8fe31a7c3e547e984460cd23f2c6ff0fbf1a5c25b467b8ff60ce233cc67b0cf212da3eec7fb06751f6e30a8ea2887310e44b247cf927e164a3ddcf8b03c91ee60b3882703c91ede2eb87b58bc613523d4d0f31fd2196a3cdc5d521491e2614683ba8a9718642a54785828a10e22f3c0e90bcd1df61f681e68ef7071417a8f968cbb045c32e472d82f2444a395c061050110d607c83ed08691c96033811c8e3f076407491028e2b01ac127471182e605e401446c5981e0dbc5e446bf8e6a1f1a35dc3d3212d1a9636382ac8d030f441da831f055519f60be82048cf7251c7f0806700a519e686b8fe100d607ca339c2830775198e1da83ab07721622330cc09032e2d6a32fc3b507560cda32ec1150051196617b87328c770cdc19c804b046518de1e8817d0bfa077c154833a8c5f0bd4014460f9f2e0bdc32a45e78c02077a0e9c1d3067911ee3cd847a8bc3012419e45bb8ac20b222d7c3d303820bcc2d745b1895a12bc14945af88061e6c3ca85899e060eea2bcc2ed0699158603382508abf0bdc1dd454b81f2079a26cc3d109b114f60358fe08a6f0a2c08e4533804606da292c72d0ca9145e02e8052815302a414944e781f6185c0f344db844e05ba26cc2ad09730c641dd44b78c3e101440b44ab82fa077a242c6ff0ca911ee3ca865488a702ec227c4f9098511061468934887f16e42aa4439916e103221ac61303cd10ce1eb80e90561104637e893488170ff41dd4409832e184c0f243b387a205f407481de8753089432a437f876a0aca1b1c31f05650d6610e828086a70a24156433184b215e218dc7f5063506ce2fe81b2864f182488b431d878e44ea0b4c75702d10c361f790be860f13d489642b9805e12da15ac6191dc90abe1e88f76850f00fc76c42758b5a23fa139c4210a4909a63fb872484c31fe4362425d84120a1a126c41f095506ee1e381ba82cf18640b3414b87d6052a10bc03f2061013e33a804e807b0c8c01e420784fa0c9a0eed0c9206e3e0a0ebc5ef0a0e18a20ddc5f7227906ce0e98675046a06260bd81de82d30bcc0be883282cf0fc4405414b8c2223ba0a2c6191f1e3e240f283471015016e2fb805a8283182c313413d838210da09ac6070be2189a097c87903c904ae30687f50c520c6c48486e91f1e424407b81e682470fac63640b58c4e024e81b880a80ff0ed41d4807d843a0ab203bc2c901463d5a03ac0672125016e05c81ce80a71014488404f80920aa411b404d827e435201ec15b082900de02f9012805b07140e3807e800b1b1c3488700800301dc016804d1ab6014c6ab8037000a00040278d551aa611ac211803d0256066c0238d4f1a963f7c12e8d50809f00dc026802d00a6355c0278d4900ee001401e800109b6066c6a78d531ab6355c22f843b0bc21794334803f093232b413a8d511fbe352c41a8d4d0b1e247201bc04d005a00dc029c04f00ee00b40268d5b000a00f400083b903820ecc265805300b60b2403a8d5f00fa3554211812b0056011c0248d53118a024c6a58d4f01e214f414a8ed880fb00b402680751abe01dc6ad800508ca01f203ac001009e0ee41d9805b0592014c016804d000a132c03b8d5b007a066c7fd87b11a9e354c6aa8295007e116476c853b0f69016e029804f00ee00b40268005007a000402d868d033602d403a812e816b1a3412782751aa200146a98d4f1a92356c0e281c71ac60ae477e80b51aaa11645188fdf0052011c6a540b59aa2354c3468d5b075a176c1db85e5084604ac2428047215e352c2a883351aca14f445e405b805a01346af86371f4e0002029c04d005a00140008015025d013e033802d009a00140e1907f005a013409f8004809b0134027812300c6053c03b80531c12381c2358de680a7014c6f8845f1bd9014e22c84571c2d013e026803d0246020c0408b6a809b013401e8001038a07040e3813508aa018401d804f210603ac0a284b5052a00a421180b522b209dc4b8805b00f6014a09ac04d00c2024205ad0830002071c0e080eb052a12d40a28077007a04d409e8dcb1bee01ee334807a80ef02d403b80630916050205ac077005a02d42418489006d02d60168077016a357c0dd8662816b00b4002814b063901de01680b5000a01dc0a5c14d0d8501de05a802d063a01dc0168d5f016b02d403081418c6600ea05ac077007a07140e380b5092201340a08e0b1c36018401491591b2604c426d8a11011a26020a0c001028205a413981458382071c15480ea828309cc22a803d029204f60e081c701da12d40758295027a197403d8bac827b1c6c6f6407b807e01ea05ac077093600b4002845500fb354c03e8093805a0534002407d8002132c01e81c1016a03c4015804700920a546a58d4f1db2150c3da4077805a01dc24a8d53000a1154000866d007a066c03e87fb1aa2353c01f86690bce07141d685e1076e179419b8d651df6221c46090b5128614d40498d4a80fb1a3413a8ca880ef0004336868d00e5016e6f681311b15014e00181311b0d013e0a580b4805b000402781b300fa00b2027c0530cc6178409e85db0bce1794000802d00a6059c6f3805b1ae601dc13d803d0076013c03c8843200623c44828847202219b40a2868d04e21ff41ac86b70602) (ReplayFast.packedGroup 6 0x36c617b83509b5f0f4c3178711067136b60c68d9a9b5716b45544da981b600a24a6c2f512990aee33a82ba9b4f183488481e29b4b1d7c19b474d8e9a420208cc017002a04624e6c9cd1551368e43581ce9b4321ac0dd4d9f9e863d642348e749b3b21d40f24d9b8c1a44240f24d9988f6205a602c5a9167512e660285a30b523002192c3250971365e1798ec69b2b181c3134d9396d616b45bb4c059816166c6024d91876a0eac19e4d8f87a607046c6c62f0775362e09681311ce936265ae85a916ad361e2d48b709b0b18341f18d838c5221d40f34d818c6a079a6bfc3ed22ad35f606e82029af7077c01485d702c135e65ea85a917b535de5c785a3171535d630683e3221909d613a8c0b0b422f9a171c2d305c62d8a6b9c89d0c5535c6303856c8f533aac73081271d2914ce00e85328eab3e247c7828907f61ea23a2c7450ea935be32986470ec135ae0e18d6b03e521b639e886c86271cd418946618cc22f226b6c06b04a535ae1af83ba9067087c4194d678bfa15421afc35f1acd31fe00b8c7e9ad3005c00a811a8a4b3e7429285e89acf057c397c72f05fd353e30a80fd1a9d35962fd854e8bcf0f5c2f341898bfa0f5c07181889ac7077c85e82aa833b0fac0ce430f912a0c3a6b0cfe709f1357e30e90d8983b0fec60e4d5585de21b26a9c04b055535463c3852d0b19353e37d84f89a9b190433a89029a9701240ef431382c60c4a68fc21f1a3d35261ec83ba9a8f17e426a486d878a21b45914d458ee2167c3e34d43987a0eea6a0c5e91a7f02ac2094d398046007c08e4d2b8bf2155a68fc0e705551cc6398852f05fd341e1ec86e5114e0422188c2ef062110e61f2843899b314c439947d78fae33621a5c2ef069533663f0873286970dac1a54cd785fa0eea669c02301d9257e1b6895e99a33e3c7c487a8999300648424cc78c22185469a4cb390d23e248028bfa901f0ef464e41a184421d820cec611101d002e04f81a100160672656c751021113e625284f909dd21b60b6886c9953087c073816e9947010407646738ce60c5264fc2f906cd32761f28c9b86ea103264bc8af1f123fba649c76b1925325628184ea99270fac1b682ef12bf257c0b34c918e4e1e8a401c3ff100518fe39c873b0c7d2ece39a8bb2991f1bdc2774c7f802a0472636cf890619316607b88f987fa23e2620c727224a1e8a61ec52b0a520bfa1a6c7630699308e0b2816b0d81307e17c83ba983b3e3c7c487b9076a1ea25d9c20d06212eb6338816e97071a342b04b23878a17d40b681cc96430f7c20647a987e21ea2204c3e908112c761f59004962f057c17f4b0f90d60732436c86d06251d563aa8654914f0ac41568049114d096612d82591cc52c2e213854e96030124023833495cf1bcc30a87691f122022559c3e52009121637e848491072acc44180ee835306a402945af8382180c30f8f9d07aa100417987810eb644ac2d786ff096d1dde334877695c700540c14adf87aa24144024ad9a09a2442566c33900960cda564c2e1171908be0e8822e9567007400a80ee955b009400d80ea8c3318641f881e495130f543ae85fb100905161f881448cb70fc432d4a818bf213542f1855694e32a243798a70808b244402283348b57303c60185ab17c91b163628bd894cb17740f94a53851e034c4834a1181de077a507c5b312e3149c7e8422d845a0cea21cc4391019256e30d881692a70b24033907e92230cd44888232901f1de440749478a4e16cc46ac5f90a9d0d267c488d50fea0fa40df8f8f1f12196c1a480f7062a0a0c16449458352068c014494380d62192026c2e10099139e1f484e686930fac30c8167069207924a0c04700920cea432c86505911dde3bb821a926317e4807492d9182010400e80ea924f145c048472d8c020f4c39649238ab223040ef492190d602da48ec88f0ad9245e29785e88fd30f4c0bc87e88d771d7435d422f922208bc19a47b98c320fc47c78f890f71244619a86770671102e179840a875305f435d833b05ee0ea2482c3370cea18ea481c28100c2094a480c5b51f2523fe30e81f291fb1e341b3482d85e620b2026c04d171923e630e81ad03e522ee34b87a2907720ec4b1472b81a21cac01447c58c3e3e72309c687117504be309812e809b0ba4026453f8f8a14fc3e448f188062082477c6151d0922fe1da8321055901365ec83d1024a23bc1c5821d117e0fd41448fb11f3e0ab417b86e10dca1fec19d804d21fa0b24012901891870f4426c82ad0bb60cac402431987a20c6446148ef85ce2dd2471c3d1044e20ca470c01b004e060a46cc01d0495235e0308fdc91ab1ba487948cb8d1a0a023a3c52d0f0e1d1c32c47bb87e218643dd90f286870d0c6af82651aa1231622d8e6c8a2f017c28b48c385460eea460c041011d22fe16b8ba2917b417c35b88bb8d12205a1d9c5fd076522e634b8067049d0d461a885e89157184c1f8814b032e1eea2a5c3ed0a95226618f83ba91170f44113817906691dd602e877491130104155488780be3a44441c019036d2206164869310f30184128486380c2424a42fc0611281214e021833a8a971bd42a58f8b21e5183e201860e909718441864847824a080a41ac4011f2d20ce07182aa905b06b41b344ab8bfa12aa415c0150495209e83987408cf3187c202867890071e7440b47fd8ec6))) (q (ReplayFast.packedGroup 6 0x10f222bc0a1029e006c22a80210122028221ecf4f08da33547a141e981421154010801b0129072e0e58f3308b63d620e5c46108ae3cea050c4550c9a191c21180a108561ae421180a10856191c32684550d6a1f54857843d08e21eb412a8463039611747aa8f530e4209c40f48ef48397108c050842b08c6072c010801b08f232c4778447988c6108c050842b0c8e193422a86b50faa3cfc8578f3d0e4211c43d681e8861343342a341e980623bec333830903d111c623180a108463c4c22e8f0c88df0bcc12944638846028421584550c9a191c23384730d6a1ae43d6843d1c8e1f548578f311e5e118c23781b90b3911be328864d0846139453887011e59118e390825508e6119c21185a704e23bb401886671df60c24413443d8846028421584550c8e19343f686b48857373c233847d08e63caa20cc61b0bd1093622c84651cd506e63a88a4c814311543268423014206e46e990af1cf906e6050847908461154326845908e242bc73840a18142156c0dc8a4d0b3906e62118e6f014206e421e824d161629b2126c4550a26118a0dcce8108f2150c728842b0a6a1154323864d0846374c73e86b904aa1ad43d686651ab61fb43ea8e451d061c840dc83010832093472b44198042006c658424d9df607a6442893b0e7d06e6013801b030d028621184550c9a191c29d8dd31cfa1ad40508819150e19443268a6f0e0211ba050ca4d0c8e193422a853b0846374c73e86b50f5a118c2798e811cde35646ae84790ca2109c53d84b50e823a0c2c685930c0a186c30e818d0e0239fc53880a114da1bcc54140a18e421a1433285390a821064050896903721bb453c40a188321bcc375904112ce280c41789091f1e20940f480a104991d0629d84231ba639f422a86470c9a1d0253dc4550a2529362138d648a77109c29d8d650b3914ee323864d08aa108c23c845908e239c435a8e73084e14ec2a785d50faa163229dc4790a7627022ceca7b150a167453f447988f21154323864d1cd2108c73284651cd6289640f86b488f3193422a8e69084639942328e6b08f242bc51285a71eae144a512ca4d05be2894084851289cb186c2724f4d88e239c2237c6f31cfd118e21184631cd239bc22b8e7488c7108c7a6846308de3ca27a6c4231e6611747a14d5b8846072c6ad4d9d8c1a0fa46ce4f4b89fe27aa13fc50d1395086e23c842304aa3c9c2388f4504fe09f4788800308463c9c2388f4508aa193432386b5215e1eb43ea8f4b1e9a0c24390821a88f311e42118f76918b11d44624f779cc2399422f8e669cc311ac22c8e6c88f311cc23c4cd588aa008400d8cd49c8b108c7228dfd1cc21fac7314f6781f6196a272c423084e13927abc9c1161717e45854f039e0618a2792c5a913813c8e0a4849a9e2b0f942064f0f937213dc4de4f038c1226f277fc9c50b36270277ec9d10b46271277bc9c10b522742773c4ff0a0e2972772c4ff137911e6211847908ce3c9a76dc6c70d960b2276cc6410c921b9a143c1d121fa03c40118295030614d41434ec78d121d063ea86b48437199c01f821b0e81215e0308856995f096c6574d2384ae3c62657c2571e451a8e6578cbf0d46348a657c6a10d3e32ba755c7eb0931137e26f88249d4707ec28c4e9580d204723a0c53b0cca1d02744c31f11593a162fc891f923e155a72ec14120862c8272dc6f5063536661fd8d989cab0dbc59048c184de2302726c3d11f2e1e243824e4981be134210dd0730435391e7898f0908e63972722ce5b08b23972721c5e30bb2153a720c3eb0127182c0494e3f8a1a143c5824ae3803e2b8a71dc0e102dd38e63a98dec9c6f17c45464e35a06e18aa49ac6d9126938c636f8759100938be1f88fee9c5b0ef464d4e2b82063c92714c6070b46189a713c3c503992efe0338bbe83d30fc40f44e2587de02d2663c60b198d33663e6909888230a4420847db87de1f6a0b4c3d302d10bf617e8cd8875b0ee400086d1075a0ac2710c031000504ae1f8812a9c3f0f447d84e1d87a61c44317833c9c2f2f3c2d38bd499af071466b4e1387de27e26f3c60b1bce189a708cb710b4e2daa707c8e716bd025e2d680969c1b0f1c0e74e0b8c1618346304a7b8b42169c53d4c7191ce31c2704c60b0c1a181c6454d7f81f235fa4a5c06b21451df61f1894a827303e43be4131825a04a40988e46826f04e409b8e449c07007400a80ea9b3b36743144dff982616b45f44df19be239340998e889b9b373454e4d8b9b1637dc09c8e4c9bfb396c22d8e5c9bf73c3c22e8f149bef362c7594dd19b9e39a46e88e7c9be304a40968e489bdb0f544024093812618a26f3d0151211378e011801901dd378617b908082bb05740c14ddf8c0620126eec3e5063537260338dc89bb70ed417985ba89570f4c2554dab9b562a724a6c52b12991d3617b874c8817070c2054dd783060cea6eac3c1039d373e6e78f3b08ba3d3a6e9cdcf1cd2374622d8e6e9b9f11a423a8f289b9b169c5514dcb928242526bdc3d30e2218bc6bd4dc9a1ea3d9c4894b0d8bde17b45864dc39b86098c1328e7c9b8739841338f228ce319bc33883369b8317b48944dbf97aa166c5eb4c478be217bc2f68c46917f0f4445f4a618bde17b45304dbd8bde44a26ddd129155d36e61ea912b100902d630580b49b6f17fc2664db185ea36c26d9c7e30679) (q (ReplayFast.packedGroup 6 0xf360fc881f139606c44f6805509e6210c484890b1f1e3e244358e3f0c160f3423789d907e2059c0f28763031a19444f084d7219227aa328c3811225135e59189c088df10f41f583f113f510f680289bc879b272c02a84f307ba0fd4518831a836307ec41883cd0c0610f440286b9103e35bc21284d50382194401281b107020bcc26b829308de08ba0d8c81b103e01540fd84790d7207dc0d844d78c8e194c1f984d688df1ae440f881b00aa07ec23c81f7047206c221ec05503f611e430186b9079a070432880270036009426581df03ee061c40f87fb1036103c20b846f03620bcc21e83ba836313cc4e581b10b3218ac4848f8f0cd229d44c38a8b1ece281a237c46b0c9a00844828ddb08dd210e3148c970c1a2812418c51900a91ae635c8ea300a906c632686530f4606c235cc05503f6146c0fb81c10bfa3e742128427103618842d991310a9e07443fd8fb48363108c01380210362164c3104669939613cc792862b12123e2433485ed13ae239c51f81dd13f519a654188e7148112f620b828084ff17c44c742179242242a0cdc8e701e740dc872405580aa267203cc9eb13e61f6c4ef407393ae26f43ed89a080ab03cc4e58073155a17fc772805480e703cc47e82e112d901560798425099a12540398455096a11ac2118125029204fc24d827f00aa3d2479c8eb91cf60164019807910863f0410b819b000509fe2118073093619343238255103e1ada02ac19b000609fc02a8e671c963c0410b40558d06000c02a8e2120ca01e427488431d5a3f0410b427f88463c9c7368eb1042e00fc0288ec280e726d43268647012a12f4039827f14f512f60798495004218ca24ac425099e359426843318c1637ea079c9cb01e61414079864d0c8e125435c84bd10623cdc4bb8003007e19a42118f47092a03cc13b8e7908ba015419889731c263a724bbc271092b194432386e7097a12524b9ca551436006c01280ef214225ea25ec9730e2e12f24b9c0f30c9a191c51244bd88d61c3c7b240f38ca2191c211801b004a3c3c37380f3093625cc001823304aa023407784950e1e11ac74f829f097925ce0798f0f08d6206c4b989771eca0a6c51586f3143d25de38b8972897b11ac79c801b004a287450684bd011a03bc74f49738ca2191c3738f0f01e612567b1846b0e263daa103cf6b0e263d8a079cf0f01e6207c2118499040e000c32886470dce11ac326801b004a1adc04680ef1f0a0a644ce40f381e61664323864d0fd61adc00d802501de3c3c4e5881b0c5624247c489731316261c24a88e7047225da4b9c6510c8e1b9c78789cb12e627d405d8a6914ce182c473830d147a08e451749f588d63e124b9c9cb145628a430588e7061a285c11c8a12892b25cc167897481e707ec24a85991e1e272c07981f901ee18ac484890b1f1e21ac40d89f51c7f27cc53481bb145527d632d89d993fe27640dd89f49c2704fc079c01b004a05440fd80f291df0fbc37d80fd11dd25be4b7897501f627e24b7c10301fa25ba518c6f50de628c252ec11311f129668798e131019141671f8a5d0a0a296271fc4f509f629526fec18703bd116e78c8f0b08b63c426fdc60914f1271621184271356271430e81ad0b2d374e1f5831a9b9f0a6c03d4da38be2189c485886b039e0f1c27f8a1e91fb109447e4da1827e00ea6b3c1bb1371359632886470bfe1b9a6a3c4251a8d356e40c81c10bfa3e7430d85c09a47206c1024cd59b46242a40ac3f11bcd11ae328864d0e02272c40a846b131d325e31586290b52183450348158ca2193440a87009617182c3068a0a902b205423c431d8dae0c72556c425155a17fc26748e1804e006c21388e11df2060247ec60111f911ae585846b132620644e88ee5078218342f88629122a0b5417288b71342266472a8239135511ae64b881913a217c4328864d03861f142ff85fb137227042838705137a182487281f9121624544d8886b116e0f045918e55039e11ac4d284371355325e40c89d112da143c75287c50bfe17ec4dc8f250c56242c435805b07822c2e40d89b0950f044c102496787ae259a4f6c5f10bda27b2542c5071c7d29ee2118a7b220a116c53fc4691ccd29ee2118f27118a3d1244bc625112e243a48cc455123129c61f18a6fa0861032536cda11215285627a86288f8b070c3e2425b84b6348a4f0ca39142a06ec4f04a4d893616f24f7c61b0b1d278e304860d140525a64de850112d9259e06e8fa292771cf47cd48e9964623a42a449198b86025223ac4751bf6398a47ec0df099d130e27b84c2910b037c25548278af60d9a3a0c60101be077a39fc0dd1f3d14e61f285388e43109c6b3466787b6077a332c233067511de1e484768b3b1d4c2a0c3d5067114ee17983ff11f911d66fe846908ea3c2229cc3bd192e3272272c4250dca03847da447d8bf6154223cc1c10c063e7223bc2f307020ce2238c38f043a0cea235c9b901862672232c3ef1bcd118e1f280b488bf06343b1859288b3278c4f9814b13dd115e77f8626887b08e4149421b8a1218a20f4d0370c45072e0a6803a814326d404ac1cb014211543268647012a115c48c81e8812b072c05084550042006c22c846b08ae086c04a41e9884607a479584771e4d07a6232845f1e69072e05081e9087a115c13b81ca88c3053c28d443d8846028479481e904ee) (ReplayFast.packedGroup 6 0x1b2636480a70825006e00d8d9892df006c6d7496d803638724b4c01b1b7118be00d862e92b7006c6bd494580363632490c01b1b1d1c4600d87108e8b006c3a248fd80362512242c01b09090ea600d83a88e57006c395465d80361972307c01b0c1d162600d85888cc7006c331447b803611ea03bc01b00ed00b600d802c91e7006c80c48e1803644da452c01b2255210e00d8fd48f8b006c8564721803623ca32ac01b20f5141600d906c89f7006c82344f980361952014c01b005113960ac902489bf22dc26bc36b16411256346827710f111e623c86f70de633f223ccd370dea33d2237c04320ad11ae2808f8088bf006c15882ad01463f5a22cc01b07f60bcc21b877b038e0eb4580824500510fe61fc895a88af0ed41d5833481af006c0678da88197006c06b80ca887b36fc5ec4427803619d480c4425803600b401d4423803242c21e6c5990b221fcc25c433187c6366a13fc1631efd06e63ed8f8b04bd05063f08108814322dc03cc3c11ca901ce3b490dc804318443fa85210bda188c4848f8911d6202c404856d0742137a00dc0211362006c174896c80ab17c40a0904302350096287862a803711ac0128055038607d44e58073066209fc1e685990b7216d403c811308023f4c0dc85f10c4e24244858f8910d602843a8801a814301544e581f5004a09fc0398331079a16642dc85b500f2044c23584011fa606e42f88627121621ac05084271efe058c3a88556837300844f589e513ce277427d862b12123e2422c82d90472276a03cc27f004a0f342dc859900aa272c0fa8073037227ac03c89e712c613ec6b941b9879a166402a89cb004a01cc19885f1224e06e21e6c27f014201540fa8025084e23842a841b980aa272c2f881f5004a09fc05080730662070c21381b90ea216642da8557079a058c485886b1efe006a1e6c62b0c4e17c47a5427f80aa00940398021104102862fd8024812b044c2008fd280e717ec3e2405580aa0094010846b012a07042fe8f9d1396186c40c86051dfa01cc13f8ee70c5624247c789b1132626f41f1825f05be079c4d0899d01ee433a039c07313690256010820080e701540128021012a356c1004055804a008402a80a10b3216d42d989cb0402275c1e6862b12123e2403989b11326274447389ab04721d544cc82d913390f3627988fd0a0902864eb899300420804012872102fa272c4f1809500aa108c4d889b5014222bc484827f092a17bc1e68a39101e299a050cf8f1f123df422f90dc80ab0084100862108f100964e5802510323bdc01089c10bda11ac4d88055132635d407b89bd0206268416f90cf13390156012881913a200844d88ef7038607d43e2898f0bfe01544de83c108de18ac4ce890b122a21ac45b84d71caa26944d5843705aa268202ac4f300a9009601080251361009e20088a4804b272c013802513ad009e2f68a6109ca0b7c51140258042009c100860313962c2c01281410c52166405084f30849009e4e581f513da070c4eb860b07ca210c2ff8f9d0c3a115c4848f890879006e0e48021004e006c2138a4b14a217ec2ab81630302052c0e6884b14760f1c516843714311096211849909f210943148ee71233052426748439dce18a4012c9091f1200921e6c3cd09f3298413f89ec892b3b9c31443cd8b7206e213fc51111f9046e1e08f1480ab3b9c47e84e50bfe3d2c24a87c5015e278c6d14025804226c44eb8ab31379008613f83cd1396046c40d8b0b0c52242444d8f890042015423584e509f2282c4ff830d13f2424407b8025140513e613f83cd1396046c40d8b0b0c5224247c48f8f108613e4186825f14f1210e13f83cd1396206c02a812b13ad13e67c48a37146229621e6c02100aa272c2f885ef03f613944f4427f804201544e584e51dcd046e0fc802184fe008440d898a8043272c13f802112fa17bc27c805508d6182c31489091f12226c1868975212203dc4c080258de63db2010c27f004207dc4e58e3709f2070c40d85ff103e262c7ce89870c1618743148981130a2b9c484402184fe01544e5846b0042109401289691302046c848897512de1bdc75c851903fe180407486e509a909fe40d827f00aa11ac0108025079909fe40d827f09f325a44e5427f93ae09fc27c805503ee272c30581c308d6207c2ff89f11f3a17c40f88629212224246368a3490630e640e744f99396182c02a846b1372075c4848f8911360c344d0909101ee26f437984f88ca717c431446478be219a213fc81b08d60154012802104fe07dc1e6c11b2122194a13fc81b079a26f44e5827f13960cc44b4862912123e247d289d6879b206c1e686470ca519461f986508ca7275c4c9854b1341191e3b1846b096e275c3b586468c9b182c186464788d61d8c25b89d70ed227121e6c76300aa11ac1fa9091051207fc0e183cd00aa0a24235909107ea0f2c11c865307750f3602a83cb0c9a191c010801b04a207ac3288235055a0f3415546b98a1e19a61f78e5a8ca7009c00d865305fe3e7c03f83cd8dca421210dc0dd055506c6305821a80ab272c0d88055133a263c4b6911d137901564ce89cb0cd217c41e68055121621ac2fd8427078e38340e680af02c6155c6b387fb1a8d015602a84f31e06272a334c1b1131d0f3640d83cc88df0c744dc43cd80aa0f3428889b5103e2462050c5990141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b64e4898d0ada273c40c881f13aa2ab64d78a83947226ea2b6c56d03ea15b44b5861185d22a0a2b6c9c90c2217b44df85ef136e0f6c20e89910ada275440d8aad134605f43a08202955b2724308841d0ada275440d89af07c60dd41de840d116a22747838a8b89fe26ea541c1f7135d24764c881f512d518464e4841d084218446b88fbb121a3652308c9c90c0e156c30889d51032273c3b889a91032273c40d89af13920e6c48e836906ea26fc4d182f30d7518464e486070fea18444e7881f135e29a44c881f5111d29ee27f89c894d3108420f81bf1f410e6e210841f0c4e29a4484839d0736209251cc4ff147129e644e802494eb1fec7244a6f8dca414a534c421083e26d41d083a31f41130620d841f0bde14242604a6785be28824fec3850a81225e53389fc8983225c2604a6783ea25e248ec5ed0a6a106c210841f103225cc2df89091be637bc41246118c220e8448e48ed8d3e1f0a308c7f50842107420f86110ed223b2530c4dd0cb529664dd812113a9295603c89a894a31d740844a4b90ee292a2b1c56302cd28e630a841d083e28e2525c9911ece26ea4fbc3e107c627da520c6f3087128fe0d6879d1abd0a9e39e82a6923b108420e86110ed224747f74a3d82c624a605789289477185420e841f0de6325251ccab30de63b4a447c2e912d504be3b883e9032e04ba2b6c56d111e38ba51bc61d1ee928d61e49070946307446a98186945f0a841924a2d8cba07ca505ca0b172d28ae0f081c91f711fa639a87ca814b029425583d305e605f40e940a589560bcc1e983830fd2102c0528a2b11fa25320e9ca890eba074a515c2f307061fa411f8028945317f4421855690eb1d442aa454185e615020f1c0fb03c621d47834a23941617244774a1f836228767de805a9437107c21088228adb171c2e287690ad9286636c84f8942f0dbc1b68baa94272ee41b58bda941b011c669818294170fbc2808a078df60c6a0d8c5ef0361281620b802c92b32acc37984ff12b1280e3bc846293ff143c88d49fb84de41224fcc2a3046527d65de8b7f05962e524f9c4011a9127c6110835293db17fc402436186c20d6c1dd49eb80520a3c32a9075049d1f4602b809d0fa127a617c90f693cf0f6c6ef49e5803200540db49e3838a1f141d649e184722de24efc23916d1096e12d800292ef0fec144824507b225dc3e281c5183d25de1ec83fb05120eb480d897693830dd44da48c587f60ed417d87dc906b1b944e0810880e7182c0394467838620d2126c467049911ce2398e6088db11b446248c180c2230222cc5fb08b1261630e8984930300644c044e5808e139229dc3850a7527762ff8e308cc70ec433146c9898e1b22220c6dd08811cae071872a8e3f070438f49db87ae358a117c3d3045d220e2998882876f0edc6d849d9875e376a1a5c3bd0695275e3368d4c93a3186c819893512f9272e1708b60938b042437280e90bce270685e816e937b3c1c81b8e2e93730b7c5b049b594de189a474c8e9121126c61ec86e51e8126ae20183ba84370f5c10d49a58c16446202dc3c500b51a8e1de86a29343040c37b84f71d7124f60b18b0e923716a44b9490183de43ea351c8711939199e301866685333bac14c8e9688d324f448d8ef488b31d4448043438bda397219ac36b1aa90c7e1fd8289059207041eb83bb05f20bec213825981a2038c01441c789ee3db209bc50d09fe2c1a098c131026e392c0998e8680df07140e38028805b0fd41e4840705121dec12c831f076e0eb45808335067201dc10e802d08b23ebc030806f19b20d0c35189a101c205340358469134a32d427b8cb6934b2db427a8b6e88d3386c6ec8e071aae36d42348ffc93431b0c18f46a380021c5c719431f87ea3e5c35188bf02120c7a3fcc39919a9198628784ff15410c7e330831f079b13fc2838bea863f0a2421b831f07ea3e5c351807f1f0e01241e482290abe1dec03b88bf0cc21fe40a4814d0f8a01bc035881f1512201482f908b0bae175424d83cd0b86370c4cecf6916ed1fe61448437063e0fd47cb86a300fe3e1c02488bf0ff207646f646a384b21a8c18f47dd91e60b22330c31f04b21984351c2a90fb919861fa83c9103e0c7c21b8f970512157c3bd8f8700fe22fc54488050452012487081090bae175430180770ff2422c0fc8149029a1f14037806b0936165c35185ab0b86198477147f9a10a03b4432431f886e0a247cf83f5063e21941e482ab1f2e089c317877b0cba043412c81ff0c06077a18fc3c905120fd42af842700ce424212cc28907920fd412c8681075a0eea12cc3f5051209647c383c9063e0eec19987f884cf093473242598dc2267212bc25704b209941318e5884b3095c77482671ca5095e12b8258933b0fd4368800105120f242af80470ef623cc03b4999847a13e231ac65d059103b600e801501d9079631a81e4932709bc43c498f8dca10ca49ac291126918de3ae86371511262e7b3887508d5261e30389728a931cf42a449858a5e06942c849818046007c4b7497d8f321e4c27c497b815e3e7a09cc60d027105ee1ed860302f6444a312c59b0a4218948668548884f0a24213497785123f4c213cfa3084e0aaa474cf8f04bd0aee715825e854f17d40b688e885470a8c15383ba83fb0aec268405180a207f24bac6c70d2213e24b9c5ed0c4d) (ReplayFast.packedGroup 6 0x1c3b24685800e20a231ec69f0f9118e668984e71a6d04ee32d87290275184655282e917ad174e2d38c0089130be432e446b88d612222b7c6f910121a14275456d8e5a0f4c1c290a7048a2604388865d14a515161ac83830cf115066a788df0fb512fe3048bf8891318a43058d3688ff140451144218d7231a220fc6a1041e0ddc41e441d9296194220dcf890ff90e6e30b86f70206097c7f381c687331b84242418b831604221adc15f036d0c9e0af835b036f01ac0db4309871a00b213fc6fb1bb9066627f86f31bb905c6144898e819305d47e8409f94da075a008c3b10f7100362fc80d71249001e003800d0ba6001c2cc88731016004451f89c9001a184418485f11376182404f8629122a22dc52a89ae813f2a2c4e440119392001c446856c801f1a544b5400d911a273a003c88d0c22001c527880b10e6101418489c90be2107420f8a73064e13fc16a82df0dd23f3c5198a2701ee3f4a003c9c912f200340038309139217c4313839b12160da41b78cb510d626a413f8540801b18444e48c97061227242f881bd0842107c7d0800d061227242f88421083e06f47d08627121223ac20d841d1bd2184423f8a43083637cc30889c90836108420e84891bf21ebc6b88e050afe2922006c00708363802003c611135e1cd418489c90be2108420d897f0c4e242c4728545083e06f47d0839d10d607340e78915116e243441b8867121223ac1d1880d073218f4008800d000e18e420e8079193605c442e8861013e204c42881990ade1e0c3e18309139217c420d800f000e107c17482df0e361c5c25f80c8911b2064439447f9392106c20e869f0a1a223423f497f939225e630489ba8c230e6430848778b321552439c39913a920360f0880b87320c240e482010c23206c4ea45d38c2227221ccc399103e25e21ccc309139217c4210841f0fea06f43058fa10b32174c4399135121615b44e78e291386149c4058399039a058c7e889bb142a26da405c309139217c4210841f0fea06f43058fa1139e44d44858e29138615b4314859910ee2574406880b14c226ea4bcc9af150627222e9c309139217c40de8421083e1fd430585d292d73f3481a806900a524763c7878709f1205e1c0802c8f2b0ffc3ca8816912f14b432c488f85de0db443644dd896e149c30f8053132e1642263c3d701ba077a184c3091391130630e88e103e50c26184898c864f13fc263430989820c2426e8327137e17b430587f503c206fc50d8a4a89bb0c24260896b03f626bc0fa83e50c161fd44df89910bda06fc50d895d10ee242c406865b0c5213744dd430993aa0c2426088190ad9039606980e5005119be337866d13cd201e733812d1d5913062608b210982207c55646a38a22390c26744c1939e0c244038989098216644d1888f132207dc4d783e50d46202e4c8860b1016239c3b189a914d6357a447c9bb21921bcc27f896110723252403c9cf0c23168c4e144c18b32106c4ea89cf0b5a168c4d989c30c36206c4c489af134632d41de84c10406264430683e322ba079445a818d113a43640eb879d136e0e444dd851114f63c2a260c9d5103613022b6c9bf0b52273a263cf8311ba3252260c1f5111e26ba193c61113210c262b689c3064e27244c6830903ee26440fd880714b225fc27f8e3521910c2619389c90c1626342608163135e131c44b8309123a13cc25a8a751472143452b491d937614044b548978c5624247c48ab3137517ce3f089e6898f182c3fa841b0842107420f84c7136e17bc31189091216209443384bf0da2279c6f78de51bd615343f084830b85131e4db860b0fea17bc2848a69123913064c683db064e272430587f50cce02bc26384c1148a1d044bc850f0c56242444d8a3b148d131e4c689c9064e201c44b84c703160de2263c3db0e82179c33386030c161fd40e0841b0842107c2f986271f42242c47284c713ce1cd42a28a66898f106c20e84c71bde15cc6f24897864e0f944e4860b100e1fd420d8421083e225c52f8fa11bce37bc41087eb0e2637d244bc327139226344c48459112e17bc51c8a5a912f0c9c4e4860b073632d44e745f38bda17ca260c5ef0982307c44b45f3930617cc2f382dd14410c2620d84210bda0c244b949898a4e17f43ae817d0aad17ae36489e6864f0c9c4e443798c063f12193cb21139e0c9c2f689bf064e17bc4db8ae70a4e263419385eb06f20f6c0e0817b13ba275430d85e9095e12b44be89f71312080c4d780df095632d44dd89a309fe0ef4538862a9313262410149f78c36149c20288e1096e07cc6af89978b2e16cc6e2498983ea26421bcc81b03ee28240fd89890a1e29f453b4327931a0de440d81f7141207ec4c48c1f07460c9c53b4379935e2b9c4c68cd313aa0de41cd8609196e0e6c304860d03ea28021bcc36906de0de44cb89a90f3a0ffc4168239122626444fb8dac99a732d41cd86090c1a28044c681f5196f0ba44bf4cb586ea268a573c56d138529f607d8ae714f932761ef89b4992f1824523482d880a1e744164a6b835a264252bca5b14d6251c52b4c95883a107c30484ea983f108420f81bf0c1a3e8249bc52f034a05cc49b4b2190322752585c5270ea216d42a7488d8c5622344864ae791ba18aa53ec41d083e298e30484ec8be7297c53e85f314c5297e2f685ef14bd042e087810b0051)) (q (ReplayFast.packedGroup 6 0x16424e1c5e70406153408486e501d206947f9816e8a9b04242f386010c3a070429381890a9a17a425784ad11c2210c27d844b146d0b8e17181890bfa080c1eb81c1138606b40d281ab03da07ac470865501a20eec20a85270a9e16cc82b85158a2a04c24e1c2e30a4e080c30e83d7104216d481f8591137f1b8436d891c85c70b8c4d7c5ed0bde2fb24bcc1ab034a19543a1483f81c623823ebc52d0fae1642419c72510c91d0e0d283d711c2061c06881df0bb23fc2392c28910650b8e10185190e8626bc101861d0e8607cc392840105c620fa3a1c821040607bc1eb8743137e279c36d8603038225e469c806713451d0e0f581ef07ae1d0c4dfc017002a038c08e89a19376199a4bcc61d022a25e432e474393421f343f089850cb91c9610188210e4a14643a189af834a06ac4d180e3136604c23a1c61d03e60ebc1d884010e0e1d0c4d749b381c6010c33349af8c0607044f386e10db624744bf89e70db61b8439984f9048620cc4d1474387ae1f843a1874f0f9a1fec2c9910f130a1b3c27c844b1346038c10f82b29347061c01480d10ccd265e44689e68e4b265c69c8725033618c631881868e4b199c068872493430f5c3f087cd0ff6164c4c28069023a423c0688ff30ccd265e0f786030c3a0f5c0e08289137620cc333865d0a5e17a436485f313ce1f344c247338a5a1cca4bfc02312f314bc42d48778a0221da419c3d71065135e1de84d6924b319c23f8c7c91bb304c2d48c06905f17b441748c597fa16a45fb48a785f2352243bc50917d521865d2847f17f921461698ba6907f282c5e9483d8a02142468b482f8bde34a2414c5010a123492405d07d21a20fe23c1caef158a2c444d08b188c73111c24c44798a0e2c42079c4f501e61f6a235c5090c1221cc46e90e4884304cc0ff423798122a940998611103608dc59e8b8b0a1e446c3058c0c846f184420b8421005a207c40d8133079e2a946048289046e08e46838b3d181a2ed450f8bee846f08dc3728fa3015e249459e85f1181a11ac484890b1f1221ac4098978846f2cf460688a7121208dc7c48d2d11ce343a210c611103604cc5528925181211e42f88421181911e64bf8c54884319a45d042379212242c7c4886b00b625e4685423188ae3dec19d4213843a3e7c0b781b38ff6197a0cdc01f002a061a099caa5124a3024308841703360f3c552813313ce20fc417802d042504ce308840f103e206c0cd81330cce268c0e083cf154a20fc41780d10dc2038c15281b307760be44628067005106ce07482a513a9066e5528c090a1e268c308881b154a270c6048e09081e04cc333819b13ce06cc11880490cee08dc07482a1135e24247c78f89084204e45008ba08463206c60483cf08f208c441e82391016258c44e862b0a170b846bb447990520d4c4304421884208e44df4231903630241e780e906a608c20d9caa50c22268c09989c3103630240cd8417081e070454489970c5624247c78f8903660ed47c48b591816303447387b9178d06ce51a863883371fec40d81b3033611e44848f89107a218411c880a88f321dc315419b833608e441e41b390361fec207866701d2142c1184133826607443018aa50f0606cc23c883e83671e0c308841702662a944f3883f07ea07441e78289005a0aac0d989ba8f0704cc11c8783154a18440e8813307ea27244e187fb1f660f3c4e787490eb2070401e89da8f0718444e189c902660fd40e889a3079e2a944d982391812249425587830b32279c30181c110a21b7c2a78c3d0a52276e11e858890a3276c147823b10851e0e31589091f1e3e2431cc9bf0f0618e2405c85105c2202c0b3450b82120a242858a018472276e60489d59c1226bc4848f89137e334460649b38c22270c4e4813307ea0f3c55289b31376273e11c89250337066c60449bf991631c464449bb83820a24518815b1a9126ce30889c3082e27240998aa5009a00b411c850f03370b840cd44798512276a118ce090a1610841188f8f121226ba118c139174104ce0e889a3154a2494118811f137e270c4e484790e0e26ec4d98e8b0a3620f441781330212263c727902b0516021476088430971272640d86109387207c30849bf9346047c55282310c22249428c881b137711e43838eb8884331e42f78420936f3a6c0948eb2936734f467d854b190d26be45386290bde34ba4d4c1c10e221a041458d48934707dc308499789723022492c50f124926467508e990a863a324c6cc0b06ea2ed24c1c2cf1715260607d86171ece1bcc6b0497f985a11fc62649799a12239c68148a783622fba109c289114d08461088213101925ae17c802888431084645494b91ba071a492c5031a69032629580c891c7014c52988fc91bf100c14481c11a920f64471807f0ef6157c37084850c69223637086db09f1222e1c1821d05e6102c22b823f11160a2c0b9802890e7182407e86f7038d137e48a83bd09bd21861708c6290bb3eb417f485185c233a241fc2e705c2326241ec2d705c2330a417c2d705ce3282414c2d718d1204e1e281ce8337339c6708ce9199a182c0cd480d8df21ca2405cce70ed633323fec6a106ee1f2a3e8c60d107e04e2285c50f0a151e0e7b38bf8800f001c3e8463f800e18fa3bfc0071845004e00380128d83001c3604765800e1dfa394c007105d1c6e0038dc68df3) (q (ReplayFast.packedGroup 6 0x18c20eac04f0a2a02b435387990f26049c3eb861b038214640ea80d101c60764408888d13ce1d0c0148937136625fa3a1c0530a2e01a424c8137215e42720eac04f0a2a1a9c029840507ae070433381d505661ab64bc86308d4f186c1eb86ad0b2616444c28445088e14b412c888d0bb2199a056c515009e049c3c587870d4e16dc3f581370a361c7c3158909113602b4071892705c62a72056c61b0e3e165c2f185d70a3604dc25b86e900a603dc1eb8743099e019c05682e3160e2c14419c609038d1a9e3c586a70d591e1e28a8127009e16643538dcc8bb30ac40b7804b0ca91456101804f07ae070420281a50be606ac2ec878702f214523c3c1ab035a0694202818703d620ca2ecc04f035606b42f981a50f6a17644668787080a20ce33c82891065191632086450c860bfc82847b587ae20fc0ef474f8c1a360a3a1c61b03be175c101871f0b2d049e0938819009d1ab638f85928d4f1e2c4c284b70c360f5c42885910b2614b4348844704b2077c3a185190e9e128435686a712ea1ea614682b08e9f09641eb855900861d3c32a8585043a40a23a1c5910a5a1b744e4471f896e371402941278406013c3a186030a4e049c2cc871f03a2154238fca3f080a15340e0861b0c06149c2f4898903120f5c33380ab09820a2c6a4803d0a9d049e02787430a9a21dc28c81c10c36180c29385e91312049c38f86c910061b8c1c88f1d0e1e3c6a093c54d0382186c30185270bd226240c483d70cce02ac47c86e307223a4c78b8ea90b66049c4938e5e8157101430d81eb01561b3426e8413100643a43c4474384061d0c1748d788e87013c20289a91366180c30d81c10f5225fc3da82891202014c47c87430be6005c333804b1441240608b8979120126ce36d8f7913cd25e620283d713751ed602789a90f520ba43da47a981d2179c0b881090c6244947bc805311f21c144bc86e3072212dc4d985830f5126a64d482029387183c03b49a9809e0e644d449bf974a16a45cf4399926e186c1cc80e30be616121ccc3d703821014144855f08ce180c33382b306c60e6425b49a985d2013c0f687b597aa2f445cb8bdb08d62f4a366c6cd1a7d0ace3c98799111a25a41b1878883db24dc20286030c360f5c07485e70dca042439689cf05661d6c029828d03da25f40a046e38f6a1b8a4cbc5970e5e1e2420946e38dc62ef23dac6e317960dd45d441418f6a165a027c04f1556050402789970bde2a7a4cbc997009e26a2367c78f0d9d26a60cc8aa0932f013c54d490184b2199a3c2c3e512121e1448a48c7918e2a7a428c5d71de520fe2f982028faf1f5c55146e3942e284a1b1c3b506c51b7637186dd09f11f864e180288faf16a4554419f8f3e1e5c0cf444b8e5620820f6c5e702e61cb41eb81c103d90ace37281091fe60aca0f6c069089619542af404f904207b4027872b8ea60422225c72d0bce03a430083d7038201a43888655095e226415986e30dba13e4222851b099d07be8948caa83db2084101804f126e07bc06880e3005207b40e881d90e8e1d4c71c86e10db62234154891d08960cec3f7859283df07bc41045eb8fc21fbc19c45158caa226415541ef809e07b4101861d0ea614542db87ef0a3a17ac0f7806708d917ae0f983af055e1caa28ac6031c721b6c370891d0e8e223433381790ea624dc30e81c10bd6443c225868b0e2219543f989011fe107b641082030be607ac027893707ae1f5c10181ed0b6e17cc0f581ab015a1452236c9a90ccd0b8e882846d14fe3c9a0f6c04f040607b40f582e28faf077c2ec8787044e0aac1da8db308ad1e1e0d588e10caa3fc2171c937035617cc17188208be7034441f42e38c0638e436d86e1123a1d1c44687530382199c0bc87110caa3fc487d87bf0d161fca027c1c9040607841718787009e3ee42f38851080228240ad85f28f9b2f341b58bba8f0f013c2a682028e9f175c2978dfc8d4f1a9c35684f88e57026409846cf8f0e1f344cb45f385120f5c0e083ba8b0b1004516435f8c122ffa07ac3d7038206940d581ed06be19541dd404f9042080c07a86030c3a07042f986db12fe03d43f585990b6e2a14315890b10ce17cc368851907ae180c3f7858505c61b3c0c381df015e013c395825b14160c1c65d46cf8a320f5c30185850406038c4d981df026207bc4dd86308b0b03d42da882081eb080c4df882107ae180c0ef80d101c6238430e8459144e268c2f580690b0a03d40f945eb8b2635443e6878f132d161606880e311c2180c30e81c1089601a40f983af07621b3c3e685eb0b091b3e88787d7111a279c367874f033d26fe4df8820943718742938d5f146e1d242f486950f4613ec47c84b11d2926fe50d820307ae26fc5138a23080226ea513c6030c3a0704011852f130a17a43e684130db6279a511c2030c3a286c1eb89bf0c6207cc1d88a30937f357c4df903e9437074450d4a218c060f5c0e08d4905660bfc36d852d10b5286e10181a50356286c4d189b303d614640984a1b840607b40d581a5035a180c0e08527031219546a484150a9d282e1748d1a94130a242f383d7146118c60cd8d390c610b8e0a082e294031aac12949db898a04c24ead13908811d16293874511a9273e0d581eb11c2270e32a8906828303a410189c3028220824e4c61d1391050608486e50c3a05043e689c98f6e) (ReplayFast.packedGroup 6 0x4242ff86e5099a18b42f185df21b6165c3cb879f09f242bc11084bc88a30be411f82b2888f087411842fb8c36103c1e584bd06b208847f0868704861b0c4bc40ad82be02b2152c36704e22652094c3670d1a11441da82fb111a0ab2038c12900e20a8611f8a4a80e3013c038807d80fa28b20ecc2d7169203ec5ce407d83ee206c4d44071825201c44c0804f0d860f2c2be857700fa07640208ca3014e17a440088c121110766027898100e21b0c094807d01da16042e18a01093504ee6238bbb225233fc680854119d901f60ec90eb01a20f2c3648413051a01f44d9412980e2260451c804f0b861b0c2078131010a022c09488f903fe04ec10989a30c0626cc17c882712fd04ee1e58360825301c44c0804f0b32101c0948a2d039207dc43b862b12123e2440d813b0bda1c34417413b90ee1c2c43b87d1122d04a603889810b86013c098808b0b3228e41e585830276288c826828b05623e7c3fd8877103618ac4848f8904fa1ab4094899084fb18ac485886b10c2153209dc131010a07dc7ec8666825304a47548ebb0f663af2038c04f00e204ec0afc0e7149104ee03885a7009e103c51c89810262021404582b30046291451185e702b2056c09d8661136d04ee4628d8901f628241b387630f3a0ad446e40718b4e111c04287c11496282443b8071009e169c22380850f82292c361840f04fa0f2c0fb825903b23f6c3c483bb12fe0a9430d8f5b0e0e1c3c7ae407182be169c22380850f82292c05786c300e221dc027840f13020f2c13e81f704b20a8409d852f13dd09f60af85a7088e02143e08a4b0d86022c027840f14720f2c51181ff00460a2c30e849704fa0ab43fd87871ad61cc42c642a1815e17cc12c81d902763f6c30d878912fd057e2d38447010a1f04525887714721114246890302be0aa47ac87171eb5057e4c085a7088e231424684450f821b0c43b804f081e28e41e58903043a0aa415083bb02be28b40fb8d8901f63ada0afc15f05fe193c38282068f83169c22387c104ee125a527c40f0796288c0ff828b1fe218747cf8d6b0f7d1f064c085a7088e21dc4db88c5147212340ab88f91b1203ec7548eb50f822fcc1cd8ba4888f169c24c8131088e055c525c8f903fe09640e889e9834e27a2524c0d501d2288a523c5930b1e186c62081088b4f143c52385a7149208fc4954a49941626da2d3ca4700c2291c4958981148e217c28789b7118a427c2d34a478a1e282c6fb49258caa117a386c70d21922492356c6ad05ae33e2356c60b0d5a0b5c6798a1f19dd04ee6c488c511ba03ec09d40499f6601241564979924e165a07ec0fd01f225e207ecc8101fa31aa11ac6430469291601180191a721302521c3bb0e621cbc2c84a3f8c3a07cc0d580910982029c0984a3b802e087c20986491205276e14483cb1f923eca1b1c16f13b60d8a2f2c5e50e6128e620b804e946f1c1c519cb63213e2dba103c2070e1e1c5c7b24a3182de0aac36e83b50e6528b60ff840f11fd289e0e28ff4944707fc20784c09443087432f8f9e942707fc0f58d5e94170b5c2d34a0982ae424c2c9429d80ba0a724c0c81f009d169e5cf85a7173114161fa83cb212228247d68fab0f021412258c28d005212c44c04a0987ea0a244329091003e2172385c70b1f7127ce15886750555061e0c3878f193d1c2e3348b488e071c2c38186dd0f5127267ed87889357182c5af47318e620eea4d4c2d7122d260601482591fe125e607d8cf6924f14b4398878909f1245e5d38b49173a26045cd4361834e19541b047eb82ae1fac3ea868d1ada164a19acbcd180e0cd45a1490183363f62474c1030e9d23362838668915b1f0c1a387ca913f23a47c147b58ea61ed42ce483f9b762ae23f0c3390f6b2b3482647af8c361b6c370860f12fa40ca3c7c1af034e0aca3c5d0b320991e1e10e808b1bad1d162af84f88e871c1c220468790221a1a38fc75f11a901b6293858d00da43622e7c5cf12351c366998d3111ce3442356cc51061a30aa353c5ff12d11a1e220897c8c8b182425284f509d918c60b18a0e8aff12144e845758a4e16d444f45738b6a1e3c3a2454d9a1a34ec5918c568a2b15fc38f44c9851227ca024c049210911b607384d088b72ac45918af487332c7c3348aec8713071448b4363899217a2027c04f04090ace3f080d5005107b61948aa283ab18343048ac2824f0a244d540f581d202b637284d081570f8c716404f8406013c0568819024e07544c487990f261e741eb861b0382149c2fe85e9031203d4371839100a61534408888d015614644f38759226204dc763870c83ab013c20280ad1032070430d85270bfa17a40c4812707ae27dc26e84b7003a008c14580d1095e1ed40d683bb09561b8c1c888ad082a191432581d50b66153a0eac519026e3fb482a8f2108b63c7c78c87af161102b61018515009e186c1eb81c1080a014c05681ed03aa0acc06881d907121e4c3cc8575111a17a44f3841306c63de21c4c04f0a2a014c05681ed03aa0acc0ec80e30b861464202861b07ae070425b84b30ae6245c12c85850a2e126c34383890e0a279c4d98363917e1e22159c0ad009e145402981ed03aa170c20283d70382180c33386ad06c60acc25b4363809e0e6433386030a3210141eb81c10d9a15cc236851709361a1c1c483631c9907b62f381ed02e2)))) (q (q (ReplayFast.packedGroup 6 0xa241e580488617200436d885a8433013c0fb861d0796007c13d828907ea105c016873102520c2c36683630bd23eb4400821886c70fd41448d488617013c30e801f04f60fd420b802d025207cc34981a510ba0fd41e587810e01092e12581ff048a0962125c2c711f101960328fda84330bfc6648fb283b71b440ed41818de62e72096c5931dae1272051c519081e105c52280a311f206b463f8775177e019c6e4825713d6341a051d0f503ee28b40d5824a803f0b9c00f404b8bde17b4693401f8252012c08f81c31ffe060427980a3003e260428c81090bfe04b42d98a1a825b0c2c096413b888225f41fc404b809e103c0c080a3003e14640af82190d862604027861d03ee29140f989cf00961b9409d404b88a2149c507804b06c51146279830b0c5637c4485857710d60d8c1138b6516522c8c5b8435d8a4e11f2185cd8716ed060600f81810eea028c162c4bb177e126a150c66d17590a5e22286890b250a562ea90ec84fb0a5c228418185ce060210cc1ff106a179a0d0c61b10050606027801f103628da09dc58b20023a42096c62b12123e2409d40a39302007c051811f0c3a3ffc096413b96c619345bc412d897622e489940a3803e026428d80a2823b23e441584c08147013c00f898102521c1c2878417023a1af40518265146504a640d804e823b3aa40968e5e814739dc0968eb480d316cc1504023843e222200fc01f023e007c0f5804f004601742078a39079601a408c8d39023a195405180628233087c02082ab02de090407ac6e106cd01a600f81eb0c3a1b0c011805d009e103c1e5829d011634e408e8655124a028c1558f9f0e620a8c39781570b2d008e02789811472007c01180f5023e1b0c29383cb0c3a07dc0f581190b66251c509858f0e4e1a5469c8c7f00d21b74492411980ea0d7486d913281eb047c038c527079618740fb81eb00e216cc2c780691a7231fc4928655210a3e7c0c087fb0aa901c60f5861d0d86103c1e5807500e20d74094407183d607dc20783cb097a087c1108241210a01c203ac15700ea44ca011c01f009e017c01140a78a5a1e8a02fc3cb1a7231fc3728067124900f628d848c8047008c00f804f147200f408f86c3081e0f2c0fb81ad0a3231fc842805f0d561ac4038c36720362234158405f98fe34e420783cb00ce126c222865500bd00660d6840f0796006410f84bd0d561ac41b3805f88be406c446403d803e047c0278a390046050400f88d30d86103c4c083cb0c3a07dc62390850a3221dc01e859902ae18ac24d890b121a1a6c35586b110d620dc40d8213124e09f42cb813b0ec61f0c3e4830b0e7a389c59d403d9a72050420783cb093201a42668655043a290a011c9810b86007c51c804f0796156c542851d00460d047ff803d0016017c0ff90850c3a084c86d85930b1e1e5c3cf85d7111a20140d0908880bf07dc08f400b84aa0a54015821f023212f400181e10d1a1ad432b8219001621fa01ec5c314163b7a011c15711a601d42c9401f809e01c401e801f00be16cc042808b0566008c0648a2280bf007c038804f0bf2149c361815f0a36017c2f484af01ea288c372846c80bf1b943cd401f803e23e401e8071009e0f2c02f808503fe292c2fe81df10860a2c031c26f0555017e00f88f9007a01c40ff8189047e024200fc03d00e228e4027881b00be007c30e89a8803f16cc36185fb0a4e103c1e585e9014e415c0488a2d003a007c0318989132d029e00b80431476104c2ab86490589017e027881b130201c401e870710ee14642fd807d0bbe18740ff805f010a029c0e89130814f199c421828b1fe1017e29385fb0a82024402f80630b26153c3fd87591d8e081a03ec5270bf6206c03e85911eea1a54648854e80fb1b0c2fd85270bd201f42a0840f0796154405384c11392104a2a8c5270bf6150404883cb0bf6149c898854f02b21fec2ec454180861542228c7a90e0901f602f80631ee900f6038804f081e28e403e803d015b02b408486e519521e3c228879f0e8613ea01ec07d009e01c4293840f0796057c098827b0a3616cc4a38fd1007a1e24150c4fb088a1aac24e407d80fa1464150813086bb17ec3cb879f111a20141ae828d09f503b60d78a4a80fb01c402780ed00f90aa623f8b5481db050420783cb0a3204c484185fb0a82074487e80ed099a008c145821d05520eec20a88048a8317ec89843799692059c5d3407d80e2013c20783cb08c201f4361851d0262149c2fd854103fe0744068898906f21d242a890eb08262c5c3c445418c3a28fc2f44461802a087c129868d097901c651c8981009e150403881878dca32a408488f9081e057c0ff85e7042626cc0b79125030e08842a640ad8c36200c3ce80ad02e71e3c22840ad9f4e32a2038c54100e2260402780ad08c2124424380850116057c52782b303ee179c29781731fb2291a230c0ad08c201c20a0c015043e1332056c54100e215f451c804f1302057c2f98483091e12f41ac821f0b4e04242ff86e51f6a31042ef84af028202b451145a78b4e0bea2f9c04f0a82057c2078981079637c4462881b0dca237465482b1051613040908d888b4f169c33c81fe8b4f07dc2f3806b1fb115f628d807086cf0ed414683670a9b1e5c27c45418a3201c2266ca01097902b60fb89010ccd01c602780ad00e111462288366891b) (q (ReplayFast.packedGroup 6 0x10403ec2391a0d010602f81ff003e013c005898100be206c00c83f505120f2c0e0824a80331f5c14480191556263c4638b0d0081017e00f89810fae013c00583f505120f2c0e1881b03ee352400c88f920360be422f865d1a3e341a00cce3700be182c313890912163e244358019163a2bcc57e8b23155d0106095804080eb2bc45638103163501c655491291531017e5928b1f15f22aec4478afe80832b148948abe807b0f2c1798a350f1219540d7819f1225006658c8b1515f62ad44478af680172604005801f009e010429384bb00e217ec00c85b3007a01842a0808e807b16cc25d803d0a321b940848a0f151204b42728834807b12ec24c4019807a1af404c8dab026e146c31589091f120064171864d15d100f602f8ad1138a38dc01e405f95962b3c56a80438bde2332020c04f081e002c00f8041008601c402f80a300ea1dd4162407591f2236408e40718796186c40588030f3a1a4c38a824f00c61c1432880150469017e0ff89c5118e01d2021c01f00162a42020c01f13021f5c027841700161af404c85c31b862a4201ecacb0cd22b52011c6f508c900661688af080170064005805f009d0066005804f0032008c1f9838711f200f4042808b03fe05cc15985e70f2205d40c3403d80160064011804f070e0fcc01e80ad030d00f61c383f30d661e4425e821f02e5008e005804f004609bc0af86e502dd008e0058019009e05040118707088200f4372810900d2010410e86a704861332020c10900824494129801d1445010608485e7131e0a2c020824310864492020c25309f6066a01ec1570fd616dc24e4023881e105c0ab83cb0c3614f47f082fb04861ac4138806302750066005804f003223e411f8023012207fc02185e680470f2c1c383f30482008c1b2803c804705cc073821f050242bc51840198016006403080910dca32a200cc00b00321a34857810880330064005804f003e1b9401181370a36081a011c3cb0d26057c3814019809e103c51c81570016207430d853d1fc20bec12186b502be0a82005c00b023e013c1e58023070e0fcc00c8041011602143618a4b048209bc155816f06c203d2020c019009e0f2c011838707e6090411f826f00821b843198070808324ac0b74019809e0f2c011838707e6002c120801900820a04358807101da0d9c15686d1111a000480d4071855605bc1da83670ff622341b2873280c711b43824041847e09041e5838707e6088410f842506c20d9c21983bb09f20be425881fe8033008c120804f0016007c28e8a850032436c17190af10362894383804f0796008c1c383f30016007c357866d05421e0c4f380ed0b5a38dc15280710ec6389403140238016047c51c800b009e007c011885f04ee218c1fc80410a32231c40f87831ed216cc03acb0d00e219a40314071957a2bac0ee8af080c72c6c563839b1625010603080910082010c33381fe80bb19bc35a4023804614640ab849b0fd6007c463800b03aa04a424c85b3161a0e6454f8aa9152a2a840798aaa8047007c4638519001600640ab8a39009e0f2c4c084610046275c11082810cde4222011d0c505c500665828ae9160e0e6c560400b809e0f2c1fb802303ee002c842807d00ba291432a8062801701d40d6804f070e0d04011898107ee070c00f83cb0ab6005408c801900e236ac28e8a850b86002c76f40758046260402783f70c3a070c1e581f703d601d4842807d00fe0ac47cf87310db620046a0407f80ba14da03ec04f1302008c51c80f7003e01c43eb88c70c56242444d8a9f152a2a8437b883280eb01d4045829c80eb050403a40239302013c1fb861d0386007c1e581f311f2105c0fb81a5035638dc23780230a32231c40d8d490e0e01fc048807d03060e6422383291ad610547648ed11d9e3b343d9859480fb16cc03e407f8386352417f807f0abe0d64346888c85ff070c6a4861d03e606ac0d288f905fe192c12940238796008c230446f809e0fdc30e81f3035606940fb841711f226040e1801f051a0a2c32a8519118e104c230821f003e022c020846f1b5605bc1098801061643ac29381ed1d9515464848f891f49029e05385928a0b0a5c35b448d8c123db2244cbc317fa239c5ff446d851a1a92219c3f32035086630d88110b2d048e63a812318ed007e027801f051208643728fb3086611b407383f505120f2c361815f03fe12241dd446d8432013c00f86e51f66039c144843307960ab41fa84170d86057c0ff802d0c3a19743988cd704f507be65c81ef197509ee14481090bfe341c33b89d513310866027801f043209ec14483cb07ea092e80d8363009e0a241e583f52036117c6a482f91f66092c4a9431f848a0c7a22fc1f711f201260248363848e223210cc01f009e105c016821906c6424480e83f504f60a244a98fb307960aac15184151ad2276c137823d04e2019c4c0812910ee07fc28c89a308be16cc7af846c88fb17bc095445f90ee117a091c12320090d8e10c801f009e105c016827b02520d8c23e901d10b911f60278981003e04a410c887703fe105c349827b005a0a241e585191f5a14143808fa9111a109c392823b13660ab465888c108be16cc7b4846d96ba304c0908bfc88bf3fb41718b5117d204845ef4219809e0f2c00f827b05120fd420b802d0e6218740fb821908a3424408a830b0093) (ReplayFast.packedGroup 6 0xe9c4108145023603742178fa30586223428984450b6e164a08dcf892192046a0a2c52d0fcd046e5e98b391786051408d40fd8c1a17bc07e800b0a0e18a41ce890b15562e4443386d70176111a1cec81f009e03f400585ef0c1a18a44848f89219212245c3823905b62dba07ec60d08ca075c485886b01fa013c306846503ae242c43585070bde07ec5a1839d179a0fa43a780f721223eb4848869305120f2c1fa8427111a02bc4098bbb118600b21cec28907960fd44bb811113c60eec21982f9073911962308909009e242c435881f07ea33441448f891f1e196c30c812503f6059c2f782b708ca06ec5a0876b05b62cc411c8b2888cb059c3b1818d133603b459590c90ca22df44098e2702d6059400344618c1a17bc22fc3cd0c510b0e66882c302a209bc4fd85b7082511461e08784888f113c5ff44139f1e18640c687ce865f0fec83840458ab2011210cc5ef0a0e0cba00cc3db0c06100c30d81c1051203747d18077024e1b6c21784410032179433387fb12fa104c4dd8e8920660074086864b1fb2264c72182190e320542220c3d7051203744f9442f8512086a216c765108103160868111005100e62f780ff060e421c01c87650189106636887170fd2279a096c711114a04b220ac415021a04444ad4415a25e08ec4ad43f987f20f6c1fd81c101ba10dc4d043f987f6070414489771a920624086811112d5077e1fd81c107ae0a2406e8967203627cc3ee40639f12059c3b190f30dd23e3c30c818d0cb603dc1fd8063183a091411c8cd1225e0e5c1d5871113d2032c0ef85d70baa21442cb85c30916120c0a8406387f617f466883ab051e0914421806303bd0fde07b8976873b091c115407787b2100c144877b073a176c00083ad0da203647c3880500ee08a43a58484873b100c14487af20d63e1c06c822913850e66484889b10662d521c3c3fb0512068437f83d912ee04444f1812720360be41154367963a316a1b2c895062d0d66637912919050b3630581e9101103f65c881bb03f62d0a027c0fd1736013c00580fd153e0b345c2404f81fa2e6c1b280fd009e0d640fc85c50b922fac27f86f70576206c63d435981fa013c1ac81f916a50d661f683cd06b10d9607e804f17360d942f8836703722d4c0fb8b3686cf07ec622436587de2fac37d83cd06350d860fd8b3686b31d3c0818bea86a714244634341971e16a45c4432f935618a2194cf8909110bfe5ae85ad16a10bee3498714845b1d7c0bf822c858b2e642d68ba484571f1444682b102de0a3432a822b09f10ace61a81bb199d0a960bb817f005103f61e680fc835f229432c4173967206ec5c340fd854a03f4159804f01fa002c2f781f7035e182c0b98628835f06bc1624173921621ac4848f890bde066c0b987db035d0b8e5ff8ba704be2d7a162ccf7185e0c7466242a581fa0a94159c5ef05660b140b989090c1209da162cf891f1e0acc0b9825f0fb62d7a159cb49173a07745d342a583f2013a04bc09717ce16a45f040fd9036013a03ac0fd00e90a8650b8bbc853b0f5c4454287905211e213fc5f90d45074e1ea81d284f719d44fc42778bde28520f2c60703c9095e20b8256826f143c09b42538b021452127c877118d092e1978898846b166c4c3422187e628d210fc00b046d081e023828683cb17b431241db87c60792010c59b004107562008634833f01e459341298be20f044da404f879a013a051c6c1119d013e094819f009e028c3068b9b0bde18a40a0c9091f1205045ce413b885e10b4406406393d2032a027c04f033e2e6a027c19f0252028c1f1860d037e0b7c5bd804f103217bc3148915116e2e947168b9307b217bc30d8b9d094a04ec401806305ca2d8a09dcba50c52245445b8909172a04ec72a81c10c060374172839d16c620947cf851f02be1062051c0a31692067e16a812882bf0a2c1468412818b21340624129972e028c0944063843a0904031412997a22f4c5a785ef023f0fb447440a38146047c0cf812903ea057c5cd8bf517d60b2c23f8ae0835f2aac1668b90833f028c08f815f17362cdc5f58bf50be209fa0cdcb7b03762cb20c3c2cb1721057e2f780a302be2e740b9c66917fd057e051811f0bde182450a89091f120b540a0cab3174d028e051811f05aa2e72051c0a3023e03d616a8b9a8143028448a40a38bde182450a8909113603d448a88b70146206408f813b85aa2cb45ca80791749033620280d9019a04fc26040f58c3a200c47c86e901e9028e0fa80a2825b089419e412983ea013a08fcbd10bde2f4c5cb811f17ba0fbc503411f972e2f4c5e886090bde2854484889b0dee071c07b88f90cf1047629381c30832187425b858d227216cc2098bcf05161a7c15886d10e3904660f487da81eb03dc24640f38c461bdc4a540ed971e239c5bf40ad95d61bd458d40a380162b5c005809185d20b8416b8cc0811f1c44333407f8c26017202fc04107ea0f2c144901b08bd006639884188017013c0058a050031007e0d6879d09b9006600582890032007c4c781fe803f013c00f800b0032231c40d8a8f153e11f455540198032149c027800b0796070c30e805f0dca04241a9874904f5017e027861d003207dc0e1852700160f2c09485fb0bd211447d684b3084d010600081db07590066027800b140a013c0058289003e260402f881b0032))) (q (ReplayFast.packedGroup 6 0xf5c093442385ca0ffe11c8a90875f0ba454a43a185d22a4a1cec2d7172d078e28081e287332a243ae86cb066e0a8c7f243878bf61d7456f4361851e00a20cec87d12c6067217dc78d053a14ec17d84b68123024456b43539afa12aa18ec3d906390d361ad805285630ab45d9880482bf147c2f4815f05621fec2ab431f880a070c3bd8113086e06dc029431d85e61e2416140e3802e0054071808e86170064210430785e605f425586bb0706074a08fc4f5023d0b0e1798383058508a610e83d108160a2c1ff82f303861e24114822708f623f425b88f700a50b0e157824111490aae06e8383043a3e7c22b828b047e1c4213bc8370d7d09ae3a989fc843303dc18f41df8ca2108c03590a3122104b661c80a18fea12943798fa5200a13ac2b283a11045018e0418150809f181c3048d36803300640968bd10432013c03184030c3600640968bd1079a02842e285cb0b9a17c42f68b3717da07d440c83db038226245a98bf3175e0f8c1de83751c5a076c45788b5031a213c44e862b0b3243643b1879d17820bbc2bc86728143018c1e68019025a2f4402780a1166e07040fa8b530c1a361431480f7122a22dc16f8b850882077c8678bc10c1e135c5d740a1803204b45e880a1042f0b7c5c240a18032013c031881917e604b45e8838717d62f040508f8280c70064031800b170a2a7c09682dd17a1018e00c8bf50c1604b45e882170be217b459b8bed07b626245d783bd00c61d4481f85b517d61b4437982df12b210e45c2869b06d21b3c3f940638032085c2f88b370bda2fb44c48baf009e07d45a9812d17a22fcc40788af1f12018c4738bc0842f0064096821717a108660058a9f05ba2e1210bc19917d505ce34f8f18825b0064096881b17e904b600c860b025a002c54f8b850a1e446c59b81f716a604845f5412d80320d840fc85f100322d4c066c1dd17d500e610b862a803300e41a9821905be033410c8039003217bc096860904ee242c4338d2303ee2a6c36b8452825b033401c801917a607dc69140cd843200e42f78173019a06640964173843200e400c81730c1209dc485886b04d607dc1708a9a84d706ec1708a8c82e7002c5e981f702e5086601c800b003217bc5498b871f0624247c4889b04322e4469181f705d22e0210cc6f3163a20cc62c8b7e825b0b7455540cd85ba2a8201cc3cd0032013c200811311fe06ac0d2818d03ea07e447c8039019a04b430482771216245443588b71032046c13582ab077e0862155cb2b00f22dfa135cb33063a2e02096cbd3023b0b7c5c340cd809e0064200811311f207e40fa88ff031a06940d580390512033486788650dd23e7c08e812d0c12129413b8909121e226c499883309d6206402c843b05120334200811311fe06ac47c88651f3e433c37487e50c3a07e409281e103860adc2ad86e307220f641558fa30bca264c13886d1061611d438e809b0cfe09aa096cbc306962ec208ec04f05120064200811311f207e40fa88ff031a06940d58039019a21947cf90cf0dd22ccc5e98bab0c12129413b89091216243c40c83d9113621ac4998bdb10223e8c2758b23100210ec08e8bd4807317bc01c812d02e606645a1831d172105ce2f78bff134a05ca10cc1bb058504b61448fd30f8a21943748f9f1bba2eec1a58bcc807317bc5ee8bbd16662f4c01c8dd304ee1ba44858fd310d606ec5c040fd838623e4051c2bd044101de1118280807318243058d1c8033006401c8b4f00ee002c54782dd168d01de051801900722d3c027807701830b7c5a34077969e01dc1c38b5516962d3430484df04ed028e00c8039169e2d7c2f7819916a900e640d80390032002c5a382e1151d00e600c8b5f009e028c00c8b470032182c04f80388147207c5af8b5d043224247c488e7169a25dc07b83990de62d5201cc1fb164d006600c8203103603f200cc0fd10360f34092804f003220641ce80c1060e20641ce8603039217bc30686291216219c4848f8f014636147be80f700ae04b437e86ff12d21b4416f899b170e00e40c78b7e825b180c40c84030c3640cc164812d0f320ed41488395114a2b7a051c819073a17bc3068629121e24cc48588671212226c2ad89ad17b62ef45c083e91b3a064c0c786d705b61d3c5b480f7014604b61ed84030c3640cc164912f0f261e641da8291047604b427c430787b607040d082bf1b2d030602783cd103620642f7860d0c52245445b890f1266242c4338909109e226c30d855b075e26b45ed8bab17021b5c2238bbd05de0a841f48d9d0326063c3a7834d01471ba438e8bd30d3e1a7425284eb01fe0c1c22180c101450d361a69032888f206c2f783cd0c1a18a448a88b7009e20641d383af87c60b7c5c78e2d16f90e9e5c082db13bd0e762f7860d0c52245445b890b10d6046c1ce809f17020b945b0807904722dfa1cecb2b05be2cca00cc0fd1036013c1c3801904010b0e08d8b331caa2cc208dcb8f03762d0207ec0fd040603f430685ef009e046c5ee850703ae3614485891501ee21ac45b82df172225dc1448bcd09ae2eec1618b4301ba3e7c1728b788587375417280af1f3e2de208dc46112123e2407e811b21920b0c7c490c9170d0b0e16f8bd2828b0da460e8b7e823711844848f8902ce1d8c87986e91f1e196c07b8619031a245445b80fd009e0a243aa8fd3075e) (q (ReplayFast.packedGroup 6 0x145c5d0400d880e09f40368227001a2e7c2d48b9d172a18241ef828a801b18740e1800d1512131449845b983ea2cb20a0c48103ea0b5459682d5028220645d242538be2189c09a860919e905062f881411f062e72085cb9f0b362e82079c4ff0bde03ca006c3d50c3e10140e1875d151227744988543128e003436c84af02fe094c4be810a8b57168c59e45a583762e2a2a1c5ff0b490dfe0fa8b38851717c41e08407136a0dbc4fa427d8f5a150a113c10901c21b943fb827d0eb6206430f840500da1a1c1ca8227096d09f60708834844f038437283d506fe089c4d8827d05161a4408545a79f062ff22d2c75d1f89167e16f8b8e8b2b0b7c59544bf8c0e12fa036c8f9034220b41c188f6801b187c0e18931095e12b4293871f12fa27dc036898502fe00322a2c7570a5605dc2f585528217130447085970a5e042a2a1c4071041145e2d1813512123e240398ba686331f5c4c489cc853b1da405a428d8c061b944e2857d053a19e2071c7f71069029607183d503861d7454486370cfa02942558821220e0c6419e839501a225b417b8517051914f62f885ed189d13f63bc809289b72c7c0a58afc89670b7c5bd4481880e11d21fec2df17210ee627f8b1a863b02240418028855f058408581f281b3036426d428d8a8a184c446424383860ff418e423183f60f6410e838b042608c406c828d05ea090a146c38b042608741578e1f0e961d6c14684f90292232a121c18315121d7410982af0f8a0bdc121888c85470f643ae8a89066e1b4400082a285730ae41ec804101c21b947d18481103e0ee45ec4481857212cc02083d901c21b947d1848117f62e8c3ed896310fa07e412f8b5a89ef3eac2dd44b3a1361206240859f1821120602082b907b203843728fa307730b545d14393821a44ba1b8c38105e619c4870434987aa1d7454489dd06e2044c1a443718d1e378424243498aca014c1ea84b707260ee215cc2b903f214f2187c5b904fd0ae65c68b5b0a7a207c29e84f707ea16542d285a7008207ec5e48c0f167e0f1c4558349181221a4468892f12922fec37982b90eba2a244a386d1061e2f9215ccc0f0ed60ad407f816712c621f430c80f7078e300c2fa8e0d039a02bc05e82b916ea0dc425942b99806063c607876b138e049412a82b90b6e2f942d584fd0d3e23b42a184808b6f023428881508b2b169429e859518222edc5e48c93103e303a2d3c59518210c3e27e830e8b4b13dc11c82db16e9167e40d8bd88b2b206c29e458b8b1625122c8c75d128d162e2ff875d02fe247a269c5ff1bda1a9c3ad86ff003502a62d885ff00a602a409f81470db2134a2bece39104114fe3ad853e8af3169431e447b8c3e1b6436f847b003612143fd8f0486f70dec3ca45658aca1b6436f857f12fa1d2c44b45658bfe37b420886a70eb61bfc4e845478eb223522a0c6df12d114fe3a58485126a091c452453b93ba17fc37e86ff0a7612121dcc9dd080617fc49a82c9076a0ee411e85890a7713ec294855688f71b6436f847a8a431b7c35344f7859e2e8a272c5d503e50ac644a87d305060ac2263c3b509870bdc3ee4013a022004a20dc7fb120904ee09d85468827106c2094011876a0042158c3d9056112ce350853e86c70a2420183d912ee04fc0888da11f46406c1b144338de21bb431f442d86ea360215cc193085a0ae2105c5210b3e0a9a104c20904160c521a5c77917950c3e34f871c855b0b5410cc2cf1701071e5d28769174106762728bdc82bb2b340ae40c383722ce202fc80f16b90106187881f0081016e20486f5033901061878bf1181e030c553804d176e206c60882ad06962e8c020843316b6017c5e483eb03ee2cfc659805a80bf2fc41878c0f01862a9c40d8c11055a0d2c5d1804108662d6c0268bb700be3024663876917f63e94379895d12c221ac41c805b038e086459f443387ea0a246a482ed009a2edc1f88cd110d2016c59f825917921dac4af425985120f3c2468433048e091412c888d1f650d2e06182d7154d0ab60618ac9154d030e18781f9061e2fc45ad834b167e303c1e78bfb073613dc5d183f501862e34144881b18223e3407b909112ee3eac7d68bc9084e1c84479876b1926053471182ad176e28bc01640c38bee1b5c06181bb10de130a1a5c1fb061f2f6418782e9154d0c3e5ec8bf10a7a0f64187834b03ea2cfc2fb8bfb103214ec608442f86b635221a5cbd916b6080406e8bfb07362e8c40c828907f230445e48ab312ca0b9445b8b7509ae3f1a187cbd90a7a208418781c305ca0b545ba8ba3022608e4259809500a62f24307818d06962eda187c82117b214f45f88b5b0402180c26380dd02c62fec1cd8ba307ae0fe421782ed0d022f24362820d176e135c1de830f116114f65ec82df171914ee55982d512ba2e8c43580951baa3eb405784268a6f1bd40c0451597020b3c5cb451386d62cc227ac5f71ba90e8616f83a089cb06e45e944df85aa2d2226ec43b09d513362c785930a5a22ea25dc6c902a112ce1ec86e113e112c61cb832f0729123614483fb114d099e6e8842b04cd122e5998bd502da2eaa241c4a10d16126223cc4450939114e2298b6305ca2e5a23ac46508df0ebc5cb446585aa118616b8a9a88a70b541688b688177114c05d80b91655114e54680c31525111e2a58a8c888308e45b043d78382) (ReplayFast.packedGroup 6 0x55c25c8293121208d409a8b3a85270e0417983f31f1e1ee4171415783f6055a146c2f305260a344848235053a0bc4183844716850bc6551854b180d0a367c787b9086a2aaa0ecc1d90689040e71481d717e5016e0068011007a027411f805a810b040c5ab405b810a07ec0ab805b0be20a342d18bcb1156304a146c3ed0c0e189c6cd8909032e3e244258bcc82af2d745af8b270b460a32042c55b036a181c14981571f1e242411a8103129a0a7402d81d702320ecc042429d8c0e156c2f881350c52143c4e6429396ba2a3c5af850f0b4638d4425423f903602720abc40902722a62072c38105e617e41e48a890eba277456f86d908ee2b3419b8177083a08fc1208029084a12bc3108524810b12ac072872d02fa12ac1e48a890eba277420b86d909960cec11983a90aaa17040ab808485172ef44558bdc821717bc0a0409d813a00f4008800d0216080213dcb4f08122ef2085c353017e0b542ad843d02162f4a118c2df1711016e5a1805b166104665e088ab17e9040e5e288ab180d03666cd8197015b2ef416f8b7e813b0ab4008403d8022003404e803d01b22d64056839b17f102b610f81fb17de206c52880ad04f6042c0118d3681b30034008809d007a2d6406c85f1059e227c66e40d9884207ec1678c2880eb447c0dd403d813a046403a8011103600640fd8293007a02b640f8a51051500f600c81fb052602b4081801901c20eb40fd83ed0c1a207c0848a510dca26c411888350eb622fc13d8e3b01b20ec43138d9b065624240c68f8921ee00f42444293853a040c17885990032207c149828b16722574293875d0be221ac2a98163039a0f1c5c342f1853a040c17885f1059e309a178c023059e337a161c9091f120aae3268bfe853b00641f6860d03ce21f44b180ad0527006440f828b0b2219346ff428b918a06e446e40ad8c1a0fb40f3887d12c63e3c48491570c5617c413d864d0b2214346214075813a004400681ff1312207c40d860d00ea17242f680ad0dee13fc15d40ad962a152c699407580ea0c64462898b11b901d61f68d7f22ae040c03a80ad1029046604e881f013a0044006828b059e0462146c5f10045046600c881b03f604642c88a5101c630543238c64823307ec6c481190be2008c632823105a2318208cc9ab182e306c60c84ff0bda0462145c00b059e2d1a13ec5ef023e2fe213dc5f10bda31440dc8c4a84d317c42f68c1884bf143c3e841698e6e148c3b382f104d104ee2d58c528217097c27f9114813b0034008827b013a0802071c4ff0a1a31d204ec2ad013a0b545eb409d87a600643a080dd013902fe16a8b4e813b1b940714013878217c41f1860d03ae141c484890b122a36147c7886b116e0b947be840909ea103402b819106fa027405f801280232e4c085881f0021042e0068201001a2d24008813b10322e9c13e80191742042c4558169172909f6006801110322e9c5cb81e9173e09ae2f6824383322e7209dcb490c1a06fc5cb899f10322e9c3fa824300322e6c5d085ef03ae22ac19888151aea118c4858b9500ae064437786eb0ad21dcc472826b02d23e840b18b9f094e04ea121cb970e5612ca0f4c885040503a60f48e2e802300341218b49002203a45d381fb04272cb42f881dd173903a640d8242802300441858b49174a2a5443b89bd10362e9a008cba503fe00442f380e9042620d2008c72d03820f24008875d151227744c484ab02fa1b64207841709963b54069833b1242157c2aa823309f2170422480858d56021424d401183822d2430689bf173e25cc4848f8910360de45d3876b172a0e04008822084270e2c07482128487003413d827d00322e5c5d08b491736090c2f78331032e12cc1728b9516c60aac100427d84fa038437287f708a509f62598b9684f7003410142438ab6089c5d240918e6a3a12006c00d0122090c0fc8b968487090c048881f10362a545d38ba50c16143c0fb8b2d0be2446c3148b7b1212087c7c485371151090e048800d172d024612181f9012200345d542538ed21de4682424381220b5c54b400f801e348425b40a9921608d2048c0a9001a02440fc825305a22da4121867884a707e415642298bc634aa0d4c2251b490246054881b01210296625912119b50246054800d0352081430f8091014a0a3454d8bd317b62f442358bd48433168c5ed41a98152081404882fb0cf105062d1829c81530034054814103f207d459941418152003423081f705ae2a32054c0a9001a05040fc8bdd0fb6258c44e89611072257437d86090be213fc311821900322f445eb84a5035108662258218835344d42ae84ea8337052c5de4141815200340fc8bd2815302a42f882d715560fbc087c6fb0cc20c6a054c5f117fe198433440738b36301a006c2d5001a2e4a036c5a30ed20b32006c48105aa05042dc800d0392070c00c822717422e6c09a89091216243448a8f8910d620dc45b807303363dfc03c8ba707a2058c5ca840505e608a43c48f95067a0b0c1b4873521e22d8a006c1f5001a2cb200bc10f035100362f883c1001a01b411382531216245443588b7039e3dfc03c80af02c6005c05486e5172a08a40b740a98bfe0f5430f81c3172a0dec6cb80a90b62068c1a8401787aa10140e1875d1512042436c8b9505e6365c853833d05260e0c00b827a844f168c5d0406d801a))))) (q (q (q (ReplayFast.packedGroup 6 0x95425e86b508aa0ec40a9803f0eed054e79f856b1db90416180803d080207cc2ea85dd005e156c11c80530f4a070c3c083bb047a25a40d786df0cc503f62ad84b90c5624247c480fd186a22a461940eb8bbe3ed2063c04507160c0401e83c9005e156c11c835b018e206c0d4840103861e943ae83bb210208f433140c7860200f4022818d071607dc016881b005e156c25c86070cc218ac484832911d603ac0638aa3155215c455540eb8ab612e4315890911d63e2430380eb01fb052c5a140eb986230d42b88c32818f156c25c862b121223ac303911d17122e442b88b8e814f10040e18781114a0ce2022c417008a0f24180803d080200b41c38a8913ba131a045c6711179011620b802f0ab60c0401e8401005a011402981f30baa029c180803d080201140f985df0baa014c330808a808b0c0401e802d008a0f2406382f303ee2b645808acd0ff61342063c301007a00bc2ad802d079207dc0194045882e13cc017855b060200f4200802d008a014c0f985d50bbe022c053c2f30ca22b7c12380c681170c0401e802d07921004045800903ee0c0401e802d005e156c25c85bf0802029c1da82c910ca3bbc7018058814f07dc01683c90802070c3c083bb15be106c4888969051e1cd40b183330d1a03ac0f282571be22b4a045c01510ca0ed420d8b011f6901160178301007a00b42ad84b90b7e0f240fb803305e60dc41228ad9008a2c0402ccdc31be22a42019c9e506b62b62017c15703f200bc00c8236805f00bc11b4031858e1f7c2b0402f860200f40ab821f005e00c408a811700b203f440d83c903ee0de4330862b12120ca444d8033082e022c0f590db0689022e0f586090c3a0c0401e80f70bfe022c14b80a7087613c453186e9094624d41c484cf114a250432e408b9e2e07ac180803d022e045407b861d1eb209941838345013610ec0458a630052128c1c44033860200f40ab821f005e00c408a811700b200cc2e14059854a150a019c599060200f40ab821f005e00c408b80fd0bfe206c1e484010386198431589090652226c3048033082e016408286b10d560b1c15e89350e89041622a8117022a03dc30e81e10136022c01481530712128c27684ef0d06236c3898ee08137045c08a840103860d4202ccb83060e096c7e18051927e126a019c21f02ae00bc0f580318c3a0c0401e840111fe03f440d81f7082e00c40198059012e04dc759862b065201448308f4309d223ec7ae4051826e436c02840598a4e1d7446a4051812e3acc3158e151c323d0c484832909c218242748f5d1f5a422c2c68f690a3e14f4412403391fe17fc0e190eb0b8612bc2a1817f098100c620b8301007a100447f81ab01fa0f24018803300a2125c24a849880a3187420b840111fe17fc40d81c30b0e11142f484af095a130438088a50446197c4ab403391420cc2018c40111fe06ac2ff81c30b0243ac2c18577095e12b426080310116126c35886ab035e13e2018c86511420ed4022849a805f146c1958157082e0c7c180803d080223fc0d584f301fa206c1e481f7096a087c22a859106f218ac19480591ff6124c450825507361aac018802f020900c63fd86d90cbe1c04164402f8c1213cc315890b10d6242444d8f89063e0c0401e840102ae03f42ff881b079207dc30e84b5043e101c0e182b71bda25a41d88935095a44e43c084e109aa147c19180af075a38dc04d8051005e00c40198ec4813735746ac8fa080a313840288841108a416c448835707720baa02cc21f02ae0f240fb881b060200f407e832b0b2213cc1bc862b0652115430e8417063e100447f81ab0bfe12d420381e103860adc1988255073612f4243808b0982026c14784af120e17a405784cb0a3e0164082cebf1d5e373c753405987621824315890b10d6242444d8f89043e0eb471b805909c2041442c90b7112623241758443077338342b78aba875b18ac4848f8912160ec427083ad05c22c745c843b19e523d446e78ef4875b0b846129135199d0e6e2ff84010386088c260828f120e0eec265837d864237b2198c5ff10ca0ed41488adf008a11e4452431f860200f4200832b11fe17fc10f81c321d612b4262831f12d10cae28d859102ae206c10f832b079207dc180803d06f203f420b833086f31f5c1a088c5223a0392198c61d060200f408b851b022a38f41988379060e370c022848705ee22ec2c943798c3a0c0401e81170a360cc408a840103860d14243835185020af41118944868b18742664331852e3fec053c0a70b1d0cae1e48301007a146c248848f0bfe10040e182c7057a24d419583bb1bda25a4190823d04ae0c1a194c32912110cae49a85ff0c3a070c36f84c50bd214b427c831f847a0c1c17382db15250c1e4e58a9085f70b6c57242f185c22caa149c40103860a241e8809501c2157c213415790420a4c0ab8301007a0c7c171cbd705470b7c5c5429d8bfe37b4208875b0e96229424287de85270c0401e80190aca2082146c4ff17fd08fe147890682af0c0401e86110032016c10240e5980a2d0204ec50f0771016e20089370e5a197452984c08097156c25c85c70bde012c0978bc0807b027440f809d007a0044006805b047e0e0417983c90ab6055c3ae8a8908ee0cdc33a841d051a03943738ed90c9e1e82146c38105e60fcc15141578ab60fcc1c0828d03f6) (ReplayFast.packedGroup 6 0x6dc0ab8be283cb053c48c41d193ca4134119833c834b144424b4021860200f402d81f90bfe066c65284010afa1b7c08984c70db2003c3a983d5052607d420d859d066e2b340c181a50b7a06a43f9876304de06dc5ef84ff004106de6e885a10ba500865f18bdf17c200845f441a98faa1aa417e84f8834b1444359808d0935066e180803d0802016c0fc81c307aa17fc2be86df0226131c1dd828f0db2003c0fa874711fe24742608663034a1ed41b487ef071e1fb40cd90db0f7e06a40d58e1705ca38420d5cdd1166a2f3c02a8be88353036c0a784ce83370c7423c405b801e0c0401e805b01461d4c2b6415396fe052c5c840eb83362f7202dc00f1032003c180803d0802016c2ad80eb0b7a04140fb86010e5a1d4c71c844b0dbe03f4529815702a60e3c11d896e82c32aac5518a99153a17b42868dd282a70c0401e84c707a6026405d823306d20cf40e8815282af166c2d08be082a737c454d8aab15262a8c54c83bf068504de111885281d7016c0078301007a04140fb86010e5a1d4c71c844b0dbe03ac07ec115022e25bc4b6838f046503ae0fb800f0c0238e436f844b0ea61cb42ad8301007a100452980eb0fde0e3c3f6823312da018407e41058146003a07ecca5093903ae3a983d312de08ec05dc2330836197c261405b801e0c0401e823700b6028e40f820480ff42341a58c1280f70d84432406b966e2fcc5e0807917a100fe43283b5051e08bc4ad403380c23f0c432855908ad00be5948b6d03762d82016c3c70be2073200dc21717a1003e019801b005e156c180803d080200b40fb882111be187c0fa803f022a045c11c800f0e22023c28c90b900d61d745448a290aaa3b6429485c10f4e126c3d884b680d7093c2df84b9093239d403f842b0e1100fe0fa88df07a610040e18053014e0eec1478239110601ac047402d8066006c017855b060200f40168821150e0f5420081c300a6029c3c083bb00f600c41c1826d11ea06da018c3d507321f82016c033003600bc2ad81c3060200f41c5802d03f200c40f580a31036146412787a501d603c42df84b91e2e3a6c7b08edf01760d1c5e0403180360c0401e803303f2093c017855b103607e4200838b005a0f2428c803115123b6c76c86e70e0206a41da8956806303c42df84b9006100ce00d8301007a00cc0898519079a045c08a802f0ab6070c1ea803f001e206c102860312461c4404780fd072a10dc17985af0bc203ba07ec0fd0eba18dc6e540fd8b7e12e478b8e751e861264799808b84c611745b5403f9042006c180803d006600bc20b81130a320f342ad81c3005a0c1c0f580a30f4a00fc5448ed90ac100fe2ad85bf09723c5c76f8f6104ca15ac65285610d1a3d3a019c03300a603f401f8301007a00cc0e18401005e156c05383d50776119c30f841b01160e1c2df84b9057e031a07ec81b0065029e179834c8067208420b882100360c0401e8401005a00cc54483871db63b6437383b505e613da019c301007a00b400d81f903ee03c4017855b0b7e12e41278519006326dc74d80bb153d006e0188301007a029c089801b03d62534102872d0cb9006e180803d00622084017855b014e045c0078115022600cc00d82390c3e17fc1ea8401038616fc25c81eb040a1cb44ad87110b0a18bc4a28161058214c425b87a70c2603f46f6833d099609e424f81371eb21c4c7ae40fd8ab612e42df87fb018d029e0188301007a208400d81c308020f54017855b0472014c1ad878100f600cc053806b2025029e1ea826d067900ce180803d0062208430f83d5005e156c20081c30066014c0898115022e0814388872d12de18bc4a2875d0ff6029c16085bf0972184c063c0c70e1e1c4c7b740c79ee61c5c7b84033805e156c180803d0062208400d823907aa10040e1835b0f0201ec19c8033069219f2019c02f0ab60c0401e80311042006c11c840106b60f540e1878100f614cc4f2803300d625ba03dc23d114900ce1ea904d0cf60a7200dc0311042187c1ea81c3060200f4019807b072a12c414882c109a61b7c00d407b822e045408982050e5a2714047862f045d01662ff82f30a7e2b7a019c301007a00c4410802f0ab6014c019803f86aa0e52019c82100a617fc019875d1512294456f847b06b500ce410805307aa16fc25c803f03ea0a4c14e803305e6106a01fc0530c3e0f5420082050e5a27144718e9106b608bc0458058806300fc03d8301007a00c41c580c701d7253432e875d067d031e017855b007e0c0401e803103e2070c1e484010bfe0af42af83bb076e12b411e854109f100c620b8301007a00fc0e180a3006200fc180803d005a070c03d80a3018e253432e817f0bf2044c017875d114608a44a08599099e13cc31589091f120c1c17382fb02960b6c56d40c7860200f401f8031082e00bc2ad87a5097216fc180803d007e045c089807b005a0c1c65285610d1a370c7e18caf08d101ee0f5803f83f200fa022c3c9128a08844f2403f879200bc2ad8301007a100402280c700a607cc11c87a50bba00fc3ae8a8913ba196436c8998807f0c0401e8401018e07cc2ea802f0ab6011411c80530f4a07dc12a83c9096a16fc25c86610c56242c4358105076a0bdc1648ca5047a08ec3748fab0fba37b41908469007e03ac07e80af125617c4706845500f6054c1d8403f88d2)) (q (ReplayFast.packedGroup 6 0x43cc5bc40839dde3eb428880890466001424d81430106052443281b309a100162228005013718b438040898a22036c04484d112ea126a032d0b315b20ed4032894280b7016c484401d803a000c0ff8301007a080c1fa83c9082e12ac069872d15121d744ee86bb12de019c263409986820b843eb408785c22d1a00ec01d000601ee40d8202803b000c00e820280b73e3c7c4848900b63e9404d401d800601ec0438301007a000c00e807b03821cb480e809901ee198431589091f1e3e24244805b0136196c5ab8b5d1b822d3204dcb5f09ce2f3204cc3c900ce0d8419740879b120c6446e8121118900ce62e836718c100866688b78803b0c0401e83f50792000c2ff801d05e60e040ff86c30e5a294c3c0823900410076180803d00f61cb4529801d12ae24d41da8033071608ec11e88a512dd00ce180803d126a294c39685ff0792105c010c41b122225a41248710803b0c0401e807b14a61cb41fa801d00f61ba4019872d004100ce0018d89063223748798963118a21f47b340218bfe0c0401e83f50792105c01089ed15be1b7c2634021882e0c0401e83f500061d6c7d782330cc218ac4848f8f1f121224010803304ad01ee00181fe80b72a3c8648aaa80432d145488f6716f1007615f823b1241003e4ab82490cc5000e0078021060200f4001805b003201ec0898095038610dc144801c80f70c240e182890eae100403d8115022e021c1928205031225b2043c117022a08140c4896e80f7070c144840105921a4c03d838f09b221240298fe280f70c2431b820480b70c0401e800f00420c2400183b305260812018c5f10bde2cda010c00f103200c4180803d001e008400181130eae100454485fb1db63b643738fe30cea009c32f838f0fde212453288b2809f2c3c48540459ba2099c215824d1e9900c60078031071e0e14180803d00060084089875708020f5454489dd0db21fbc02287d9114601ec3a6824909f1011e305804e80630c0401e800f000600842008757022600c40e183d51512277402284c7017600dc1dd40318bf205fc11681e50062155c29487dc808b0bd42a24037851e08ec014403182fe250454040218006003c40c8a890eae0c0401e8105095605f40108ed91bc63f8c018838f067e0ea414881d4806327640e9402182fa2a241ea875708022774396887501fa131c2f540158bf62c2a004c01905c5000e180803d00060084007800903860a240898095086e006400e4009860200f400181130012009c0108019001e005411c801d88021a4c0e183d507760d6c053801c802b000c180803d0012009c08984010d26003c00a884900a600760f987010baa3b6c71c4015860200f400180090042007400c8027022610040e183d508160eec43282f5014e00540fa81831f561992004c301007a0a4400181130042003c2008009071e1d4c32f82250dce0ed40e18e3913ce175401881f28013003c00180090042007400c8301007a07d41c28113080200dc32082511092005457181f31b2217548778e38806f0a441d583b5022610043738e390baa07440f94009803a0c0401e811308020eac1da890513ce2b7c0db84e48007000c0108019001e00241c78301007a018400e8137008a207401b811512de081201bc23900a609bc01b833a808b003c004838f0006007409b8301007a0184022811512de0412022c009001e0c0401e8401000601141c7801d026e0b247d68fab04de1f7419d83d513ce289c0c140458012003c1c7801d0cbe09bc001401d8ea6003a001c021001e00241c78301007a1d4c00e8289043a28842388003141a0344023811712d900760108301007a003c0048753071e00740018dcb022e0454022808f0409011640f800e80070c0401e81c30802003c010801900121d4c16482390476000c0298533008a2794490820480070c0401e8019227e1ba428c824f071e09543d5805b0d6609c42de81610676000c40381311bee11cc103405b949a1fca00ec301007a003c01080090a321d4c1c783ab0522079432f8225003a19740d4809a803b0c0401e800f00120e3c010875303ca207c0774009804200640078301007a093c004838d0c22016c28e80990b7a055c00e8e75022e1fb42268d9f12723d6202dc0210032003c004838d070a0c0401e80870a3205e402d87ef0fda125a0bcc887080222040f983ab0baa08140308922810f00840078009060200f400e8117003214643f79122803b003c0048385071a008400c8301007a10040e185190fc6021c07782c9064a21944a18693003a014c0f982050e0217541e990fb08da2842077c289051e03bc098808b87422a6a043c401002a279443281f3076a0eac2ea820502f2352c19e40098042093c00c8301007a002428e80990b7a021c08b844d046e055c7998f171cea022c7a14087803216f404c823702ae362c7998a9f154610a454e405b8d32405a004c0870012003c00a875300b5021e0108019001e14646528eab0a32126a03bc08700ed07961da83ab1599016e7e188528043003c180803d00b607e40108819070a0bcc14983d50bfe15f411c841a8043008440c800e836f2b3456c41ab9f12052c5e2419b92e6189c2f88c3e8043016c0fc85ff0afa1b7c180803d001e1d4c1ea829303ea044c20084c70336329401083690fde0e3c3f681a503a207cc2ef81e50356) (q (ReplayFast.packedGroup 6 0x1960008301007a018c14489b10032018441083cd097e019406e83d70d02199a032c06f00c20004180803d0512000c01886291212242c48a8f8f10d622dc13d806b00ca102459882e509ea25ec5b3406f803201840008301007a018c144800316b22fbc6058bd7178e0dbc0eb8915116e1df41728b3d0e7e2dca033cb5f14062d32009c9a700262cc2032cb5d033e2d32031c003040601860008301140a00f2028c01d00530914014404b87e2029a007c1dd170d0006180803d0006000440f804b001e206402880191c12018401d40518ea6279c1ea82f3070a0cdc33a805080c30064022805b03ae24247c482df02a62e2a02dc01902322fba028c38505e61d4c1ea82390c75012e0008819103e003c025800303d2016c1fe82df171201445c3405b97ba01665ea8bd300a317b40ee404b800600ea022c28b17ad00de0ee8bd2801f000440f80030401002630381028003000c007800104020c0401e8009070600dc5b082e5170100de16f82db16d100261ea81c1065e0a3c1798245011e08e411740018006000400c81b5001e0c0401e82030402002447880368013006425c8008806f2a24255817d0eba253409f80cb1db61b9c33a833b04760e52004c0090076012c01b403b81822d3a01bc0d907c60fa45de400f860200f40008019000600dc1c0881b1c12003c0fd803108be00647048909121621ac01d8c1d17ea2d0c04f8b90801f00dc000801900060c0401e81ff0d86088414782390c060e041798045045e2b7c047875b0e962554033800e806f000400c80031036382401b81fb00a2075c5f7811916a50146484890b1f1e3e24435803b007e01fc08c840902ce0aca01fc01917de169459e403b96a62c9c0dd8b46806f000400c800303fe00dc2858318806f0004001830b00fe093c02d862a8067144403140218222368200ec28f021a12bc0678ff0800b14448254001860200f4001801d000a221410083c907ea105c544875d0da200040108387159a0ce41dd8177006d008654486d1000227741da84c7021a04440a3813f0b15001600e8005006612e4180803d0aca12e4180803d00422082019c003000a12e400e8301007a00cc2b28097011a0c0401e85110b3220841e481fb082e08f40378c9101761e8a019c097097216642b2851110420f241fa81fb082e0224032850500a224fc43c86970b250016180803d000a08e4002801d060200f401d800307aa206c0448059040207043968741065e08cc196828f048a25b2002c01d060200f401d8005000606d4019840307aa206c044820103821cb406f8415090a157c147823b011d00ce00e8301007a00ec0028003080616fc40d808904020e5439690e10066043408882bd124100ce49f80df0e5a06d401f80611b8605442888032807717fc4108417060200f40028003007608e41798adf0e96011412387a0808b0bcc1e481de807700ec02280050f4a02244108417003a07ec180803d079201bc11e86b480df02242ff8083047a24d427c88a505ee06bc0ae83388077011401d80050f4a02242ff8821082e0074180803d07ea0f2403b806f02860204046814901a501be03b8281047608f4037809b07260342022c08921c200ec00287a51042105c00e8301007a0fd41e485bf008a370c0a18881076a0afc20d80c6808b2dc42f681ef09fe267201dc0050f4a02244108417003a0c0401e83f5079214440a6814f028e08fc022823b00764314068c077005218bc4a2823d0f02198c29881ae808b436c41084170b7e1af46e18033808a2daa002c301007a1594410801d060200f4002802184720bcc04485ff082e0fd41e48adf00661d2c010879f0b1209140e5403385e602242ff83c908362b7c3a580210f3e18b427c402185e60fd41e48651048e09140d3858901ae00ea002c08900424314180803d10420fd400e8417000a008401983c900ee03440a180810292053c069c23f09a218bc3fd89fb066d03460448301007a208420b80770bfe07ec1fa83c90006436c25e8045047608f4037809b072624d43178029114a13e419c852f0e661e2c2c787630c0a066c4848f890246059c5f44033803a000c180803d0d7a00cc6e181430292053c0fe888110ae115a019ce0b16e225cc4848f890066104c5bc4021800a02242ff8821082e0074180803d07921444010808d047a020c49a88a509f202ee17b833704e2128204dcfad1fc60df42c44021800a02244108417003a07ec180803d07ea0f240018065004224fc2c9902f11ae370a002c01d0b86144404485ff104207ec180803d00060014046823d010624d44b488a509f21b4417b8733000215ec29287970ec612ec07b809b01760ad460340bb84d20d64642409b8bda026c15a9157014f0fa45e6409b935625cc48483291f12026c7078fa518e5026e7d28c8c810708f42888fe3013500162e180890bfe208420b83c9003a0c0401e808305e60dc420d8005126a091c4b440058a22001479184d081131904321852081070c0401e800310420f241fa801d03f6105c03285c30a2217fc04180a707ea0e4c17a831d21c20142041c41707ea020a010c301007a000c41083c907ea00740fd841700ca17fc7058b7112e624247c48033011200841da80a795be24d428887fb0e9622946db8295088a178c45d85968113000c5b886e91c1625cc4848f890066) (ReplayFast.packedGroup 6 0x168c28385ef00022eec4e98057003607ec4bb812316862ffc0628e27102608e4069802b02ca02cc5bc86c1016100c600d803100ae00bc00d800912121d540224057803601ac40f805680d7006404a405780d6006c0178057006307ec018406b805e17bc035800901b20b0a022c1fb008901ae2f78ba701d22e92022c03100ae01146098b41171e027c08d405797ea01ac5f940458b4638a44848f891c5e2d0c03a8b9080872f340a08bca8037010c00d8bd1005e18340f0814703ae24247c7827b008a2e5c1b183a6808b006c5e8802f01b22f4a00dc057005e0f8c000860d0032006c5d78bb50bde141c0eb82df0e9e24245be80f71f1e25dc2048ba88037015c01780430c1a00641de80cd17de01145e083630035033609885ef005e010c0008057077a18343148915116e45741b980cd10321b8a066c363047226e202bc02f0032015c5d0827d026d015e017800100ae00445d780d91761015e07a83bd005e0f8c02185ef0206206487f4043805e183400c80010086015c5fa8c0d17ba2eec2f783e3077a01145e6850705be1d3c1fb8b9080af00bc02b8bd10bde00da02bc02f0086015c02d801b07f200c40664057805e010c00085ef00ae03760ee8bb080af00bc3068019077a015c0eb82df12121e145c58755178d033e45580cb01de0b7c0a24057805e0ef409888ab0bde0fc43fa860d037e18a404989091f1e032c7be80ef0ad20da47d08c1d094a2f0a021c02f00ae00bc06e804280af2fd45d380d917fd010e0b080f5008617bc0ae802f0c1a0494008899f077a077428381d705be1d3c18d80931212242c487870f0dd61bbc3898f8f01963df402b80ee813f033c03a402f805e027c079881b16bd03ce04f8b5300322d6430381d71216242444d8f890a0e17bc0508b54813f07e4017c001003200bc04f8b5316b22d3c5a5860701e62d240eb8915116e135c5a683f9018103ce05f809f83ea00ba04ac15d181900be1008031000200640e180f30802044c0178bab175e141c16f8b7d012a1ba40a78ddd00a62eea017c113003200bc5e881471666181c0eb809f12122e044bb811f1f120d6c02980ea805f00640a682a3029a006c2ca860703ae027c485891510d622dc26b8b7f05ca08e4017414d822610040e18019029a053c029414d812a100408986930dd2070c018801907b225dc0a7882103e604c47f185d51bba40fc4028735066903ce0a680f30a2a03cc00c815513062e820aac15701e6181c1568b9b013e2dea079c03102aa057c5e881470002181c40c8bdb0a0e18a4484884f172e03cc07b82d100a606340b483e7142e0d3a0b4cb6907b2187c5de801706f6068c120822a82bf0ef40188019097e04c4314890b10d6055c0de81cf039a2c8c0578163003212fc0988629122a22dc484881905aa2e6c1ec8019097e187c0e18ba5173a2e7c71684a50bf60e8c0af882482af0b54596415582ae05540b0cbd100862e5a0aec0191742010c09b415782a22e9a0aac03102620b545d385371bb9054e2d18b4081032e9c5ce8ba5038e0202079cbd3043203ca0a8c2d517b9053e1448977085d053601e800d169505261f08102827f0f142f88102820318341f1842c81ff001c271810101fe209436085690e4609ca083c89f0dee172409f40578fea015c0df856903221dcc41184a7020e215412e871b0d0a1f4c2188215060a19aa0a3c01917ad050e0e08258827f185c15d413d849e010209bc01917dd04c61e6804081bb0f8c06e412f935e0102091c1c50919047e0e184c8807b0c0401e41198c0e078a074c50701d1045e3188e26822b24f448540978b5a1434303894f012d04464ee851109061adc2504105878a0412074c60d0b4603a2086c5ed0c0e402c49d41058bda05b4027c60d009e189a03ac60d0bde01d2077c60b01dd040e30385a3138103f627f873d0b5217b41e1860d121a20dc485889512123e3c44e83e906da36740b481e706221f1c0c9818f01fe1d8c3b7903304221ba414286d509520982077c3e5136903761f883ed19e1026e284809a81b317bc08f40bd8d3e00b2058c6a106ee1f243e5876d086618fc369871c805b17c43068627121621ac01681651c1a02c405e890d106e243c49983e91b3a0db43a78057115a1f243bf86f90e761ce43b784330e521b5438e40d78a1a13fc68a40d3820206546d340d192123e3c30c890b10d617c41e3802d1c1a02f40aa80679f1e06fc3fa83f10412019a067c86901973e3c7c485630c3101161b58044818f13742c940bb815e204a053c7b71fa1026e50e86288103168c040409786da1dc42bc408fa2320732044d0cd1275000e001862a810b2c8c435890b0b52173c153406f8e7a01ba041c14b10e2135a040c4ff0de60b32037c36d1a8901962d1806480d70fc40a0406783ba1864003865a80cb0fa40cb812f0b8e366a030c50101f61d3a022c19703b5004e30689aa80071404052400180020c0401e80030026205c09e820080270004180803d00c60a244d88061000601943d688190026070406e835304363e7c33389af04960f7402280850b3608d44848f8f1f1209ec0338409179a40145e1404580322f5c1728b7280270064018806b00de016c022801300ef065c2838d9c80df01ac0188b5316be2d3c5a6850707ca13f2035c0191c122d645f78bd7178e303459e845103ad)))) (q (q (ReplayFast.packedGroup 6 0x2e002801105aa001440d803d1755001640c80051036002c5ed859f0036206c5ed83d901c243fc3728fa2802f21ac054400b800a206c5ed82e915510016002802d001600bc00d81f5002e00cc45888b510d6227402e859900de0144032406f8c3e070c29389310a8e12b44be84b70f7e390c34884fa80cb2cf425f865280bb18ac028c1f5002e006c27f850d06fe2fe45ef85f1022d00ce0fa80170036135c71683e105be00cc00f8b7f00562e52019cbc717160d8c5d0402f805a002c00281f50bf614d4180881b002e2f4c5998bd700ee182427f85f10dc618a4485890d10d620dc713816322623f141ae8bcf0e6a16643f8400b9a46002c1d0821f005e1984028402f843e04f47838915116e135c71683e1075e0ba417283ff1531002e40d8a9b005e206c54d800b02e20e72005c81b1536143c10f8f071212226c1808bd100160a841bb8b6917a608e44398b968017001440d8bd10bde2a6c287821f1e0e243441b890b10ce242444d85a3005a002c5e98873172e00cc0578419089d00ce1ed81c3024e062430f866702ea0c9c2c2402d800a0c0440d802d003607d4019805d05be2cac0428b8880bb0f6407086e502123e8c7bc91250e0a12dc39387610cee05ba019cbd5010a2cca016cd230cc200cc016805100af087c1d040519e0e245445b8e2d07c20ebc0b883a0806700b440d8a9b1af22f54019821f005d00ce40d850f021a058c2f3802f85c22e02016c30110360064097813d0c2212e42df802d077a0dd40a483af0a323c5c1cb8239072100b640d80190c2204bc039890d106e12e45ea873d00de1ff45de8b69047211d2002c81b040200bc016807b0066030400d805101be015c27984ff0a1a2fe45ef8005095e01e202bc3db003601444ee80ab116a22741ba860d077a076c0c680df0c56166416a80570546186c86c87930afd015e2cc801b044e0b1430d90d90a22015c26840518c1a02ac45a889d123608c2019c3db00f6006c06f802d0dca3e8c26f807b0036042439a86e507b6037c3a08163005a0dd41de80ab1162225418b820d02dd00be016807b00660144060807b005a00cc2d1860706ea006c1f18129005d01461de801b07b203843728fa3005e17c409f814907c62d22019c07b005a0dd41de801b07b61d04028805d01820ef40558101116a03dc44e8f0709fe0f6c00d874101be14345ef8005095e00cc421405d8c0e058c044823080a30f6c00d874102c6037c37281090e6a29bc2798f0702de242c1068364805b01ec00d85ff10362d3c4d68091170201445eb805d166617c40428bd50a4e2f4c16784ff1f062e5c485886b1c4e058c5078971179e166434f802d177a06842ab87ff0a75017630d801b0602206c0e083db17a60b3c27f8b9700ca24c44ee84ad0afe25f4325874913ce251c78284c500ba2f3c1c886e302e5019640d801b07b61d045e982cf172e13fc0b180df0c3618344d68d7917aa18ac2f6873d01fa2424485841f177a226c4728b690f3a06842a486e90ba2147c27784eb01ee10ec2db85c30b19014640d807b0402206c5a78065177a0244306801b07b61d040b1808917aa0f6c3a0817502f60ab40288b96811317b4044891a81232d3c00d83d901c21b947d18bd3172e13fc083408188b62c0a03cca0f0b66032418e8639108501860df860701f6018408c84a50c8a0e8c2b3882280ef2f5400f8bd680eb38a42d340738c0e38a4143862880c7018c54b406b816e2c8c672405b90d6204a02bc6df0db225f2029cb2904162dc2022c1f5004600045978023000201140fc8baa808b008c0068001176217c47c18199122a2eec45b8819177201e45d4836300870b7c5be40318ab60202011c1f50046005e40c801b1036156c00b85990432168c25c8275168214442f88bfd1f06242c4358f7f147a204a00bc01b10360c042ad803116662f6c2f883c5026a0214485890d17aa21ac44a88371026389c0578163002e2e5c02286e3177a025c3b88bcf0f8e14440484017815e006c40d8bdb05a22da415686e502de042400b820d0e6a439c5de4017802e101430f86e5195226c432a83b5034614ac1574031803600bc2f88135121624544358895116e204c7138b2309ae02bc0b180430061011623d84d1014e14442e040438226014c20281c30ab60b9416f814f16fe2d845c485b708f617040534031877a006c16a8ba506ea04fc16f839f16f61b940b78bb3021100be16a82df165a2cac015c0e10dca0f647d1402383ea07e44108301003617fc0118bdd168600bc2cc85a100e600ac5f4402f803604d4485891510d622dc59184d7180e2f346568b9105960b644f08ba68047006c2ff83010ab6008c2cc85a1005e36fc5e7802b8ea200aa017c083005e044c01885f103322f0c4bb811c805f055c2f882d50485008e0178b330be204d40118909172e3e2408980eb12ee0e9a017c08307ca0ef43fa802f022600c40de85f1026a01546f3890b113a1ba443580271c4e0a0c18183a480632cc416f8977165500be1f281570be204d46f3890903023e24326402b84fe10fc06d902d0a9d006e00d881b0036207c00d8057005e00640158137181a302c2f783f10a0e04ac0498b8b0ed60b6c5e3823916e500ae017802b0096016c2f78077008500ae00d802f0062304c0228bf5005e18340eb890d106e243c499890b10d6) (q (ReplayFast.packedGroup 6 0x2422030c00d00c224247c4814b166101860068235004a2ada01fc0330c1600fc030806b843e00342f88627121621ac7138b2303da44845c44065903e2d0202ec00d151900fe019860b007e018400b8aa3224201745c44061807e01740068a8d001a0bc202ec00b051201f2019c005006621ac485809d0c55011e00682048067011c029821f001a00cc002806b1555014e006806e808f00340028b43002e301a01fc00d188e00f430586271212242c7c4886b008e0ef40778373007e052c006800500a60ba426d8017155d014e005823905d22a42023c03d001a311c3058627121621ac023803f801a087c01f4047801a311c01e860b0c4e24247c4814b008e2cc454c8a1f1781011e01e8047103e003400c85bf027a061400585191d9607b4173823900a62dda02cc00d03fd011e0068c470c16189c485886b1212226c7c4808100e620f400b812d186d00f6006802e802b22545078313128d003600682e9002900de0cc8bb0802b002c0068125006e05c41ed803d00020704287806500ba100402c81f717562ef45c083eb0786011c099801517aa17b4030831a808f00045d58bbd05de0fac3fa800501d61de44ae8963012622742e685ed0c561f4c5ea859905061d44023405980b20176032803700ba003401e800100f201dc5a54079801600340b8803d05c22d1c0908bc319262ff203bc1211761019601b800b001a05c400582e705c21102030c6f317a501465a788ab177900de0068125027a01440068125003204cc01e860b03ee2f445e985ef006e06c2028c05100bb207c423800c80a301440068125003204cc09e803d000a20840fb805d115626f45e5405d96a62d7402e8dbd16990146028805983ee015e002882080a300340928019026604f401e8051010e002c4de8b8f04720b6c5bb4051801600340928019026600f40288143169d014600583f1137a014423e8bf2808f350c46a403d800a00f45af8a2b05d2003201ec00d000a002c01e817105c22e42021c6c70c5900f6002800d024a00640998bf50bde183428486291212242c44d81e1024a080c2f78005103e304c0308bfe806f24244858f8911360282016c037169d003600682df005a006c02180df0cce002c00e8843001a0004015803d0c162df402b8b87077a0dac5204043801a002c016801b0056010c2f68230808700f4006802d0036002c015801183320472006c02d003607d41ed800d008600f430581fb169e2f5c1f8801117a640fc2da81dd09fe401437986d90b9225843dd8573107206340634043805a011400d81fb001600ac01d802d0036037c01e800b008607ec455801d0cce210c023801b001600ac16f8057801609145bf4047848a2ef2021c03d005a006c005802b03f6010c2f6823117a9010e00080430462011c16f83bd16f9011e0058235019e2422021c045002100f6016800503f62f7400d800b00560ff2016c00d103e2a6c02b800515562a6c031808315322a6c211800a801b002c006802d003607ec000802b00862eaa016c063001b003400281fb1041004602c8b4e801b002c006802d00222aa4550803d043e2a94549801903ee2a3c3308f8d219203dc4ae896314a6225444e862b1b56283c4a3816310861cd4107823b152100f655480318ed22a8433085511e0d00465518aa103ee17b40ee8a8e801b003410f808a801b00b40238a9a80170034018800b00ca07dc0028ba70c1607e4008821f00790196005800d172e2e740028ba7033217c459681f508e900c603b8065001a001459685f1103e00c203bc00b03ee01960058045001a11ba01ecb7b13fe2cb2008ca95001b004401e800d08fe2ce42f886b8801b003401e8011001607e41f78e37021e2a82006c01100ca002c0068011007a0b541f7830117a62a6c59986fb0fb6006c2f8831b1bce2574279859910d6389c40981631252122a039cd19143e30ea01ec00b03ee004401e806588fe0b4c5e9405197a2042c5ed403d801607dc005803d03ea087c56e403d8016011401e40478a722aa201ec2d515350046002803d0022011c5ee8187000a062a023c00b03f2001416b8aaa802300140088b430016003460380851826207c0a8403d8022002c017800c802f005c591402f805e001400d801916862fd45558047013500be00285f10bde3122008c00b000a004416981f5155500460e481e1000a3ee2005c00b16920044005802f07de00f459385f116aa1bec27f831a807b07ec05f401180a2002e005803d005e084c008860d003607ec5cb83bd00ca2e7c0c082df08722dec1ba8cad174901960fd826b172d002e005803d805e0194039807700f206e42f8803d00362fe43268bb10cd214344ae8bdf10d6045a03cc3ed0be205040dc800505aa2ff440f819c80ef00f40dc864d17622fdc41d8b2280e701942f88005113e2ffa032c07300ca030a039c06500df00145a14065805e0b540fd8005033901762d18b5c806700142f885ed18a100be019802f00ba0aa45a4405d805e01460028b5e80672a3c017c02f00a204840198b9c80a3002c019c02f006604e443e896308fe00141554033805e04e443d883901f2183412f850f0b92323c0028bfe805f2a54016860d07da0c344b1887d03b2079a016c0051555002e5d38005800200b4017801b001600ac0028042805f00b400282e9152d00b640d80051755) (ReplayFast.packedGroup 6 0x2eaa004c0070c16003c00180150022005402383cf103e001c305800f0be2000c006800b043e002400b86e5004e094c7d18627016a02bc3fc40098be2000c0048baf1772242c05c8012802b000c031401390d620c40a0401193fe2df2007c003001a2cba002c0051775001e0028bbb0007001c40f8003000e006400d801500460f142f8800b0056001400881f900260094007801d00520bfc2f8812500160adc06881dd0c5214345ef40298bfe14444a3808d00d2010c49a401d8032002c00d802b000e00542f8801103f2000c01183c5004a003c1e783f50b32007416d8d92803b277400e8a0f128e04443a4831d038a05640ad85890a0a11140d2400f801e2d1a012c5f1000a37fc5ff8a0f022a3e0a008c0190006001c00a8011000a30342f881f916b207745fc40118be2002c00d802b024a0adc2ad85a3008a00446bb8b5d01a201d2011c5f1000a23740fc8d8903ba231200ac00d0006006400d800b00562cac1e1803300290066003881f0006006401285f10046009c10f80990c16087c01885f10b321984314890b10d6389c0b1835c804f00142ad85a300fe27345e5850f1c81008e1e2800511ba37fc008803d043e008a012c00d02a6087c0148b2b078600560a9813b00de03945988b4105de239c1b685ad12ba005459a4019800e0f3c0018599004a182c013821f005e00642ff8031013227740164031954a27fc6bb4019803204f4552911b171500be0138007079e000c2cc800d01ca17ec01489dd027600b62938059038606b430e85e921b212b43cf854c8053006459e4027804a182c0038003001a002c2ad85a3139a2d0450f89ff17e6005c5c74025800e000c002805311ba37fc01283c5002200f4011c35f0be200140118a0f02c602740474023800a2a944ff8ce8802300142d18c12800f002c0038047003600ac0118011008e00c4011c0470036008c003860b001a2ccc2f883c500ae009c014875117ae11644a3816301ae023a014c5f1001a122c0e688691f122ef458e8bd2804f01140284023804e008c00380470036002c01580118be20042013c0470046001c0018027005a1d442f8800b0052006c2f88003008a16845a78bcf01960c3c43480ba805b17c410c800b00532f5c52e802c804f003400580390879008e023800b003600ac0068b33001a1652003c00b008e006c015800507fa2f72001c02f0be200a43058627121621ac71381631646204c487893312123e241e281bd0fea001c01180030036002c015803500760fac1778de7062a1ba41418027103e017201dc1f9169900d601785f10052182c313890b10d6389c0b18b23122a22dc4848f890046000c01a91290296135c5ed8bd508b22f5a01ac00b003600ac056402f8006001c006802f00622cca014c0030046001c02983c50be200145e68b5f17fe07e43048bdd0f9a3272003c003024a001c014860d037e002c15b85f1078a0414027862702d60594484890b007e016a014c003000e008c0068b3100622ccc6498064800f008c001860d0036049400582b7000a00ac02985f1078a0414027862702c605ac0b2890912162f344e9804b1722301c7c7886b22ae366c2048813000e303422c8a0f051a304c05e8be88047002c15b8003024a00a43058035037a17c41e286271212242c43588131646389c0b58165007e006c0158055103e002c01d802314ba0b8a02ac0030036002c01582b7024a00a43058035037a17c41e286271212242c43588131646389c0b58165007e058c48789331f1201540fc805d80362d5c5a38b5d00ba2d645078b5516a2038c379869f053e1c7202ec7691f4a2d5202ac00b056e000c09280290c1600d40de85f1078a189c484890b10d6204c5918e2702d6059401f8915116e01740118a5d17ae263402a405d80be2d3a01fcf891f1e1fd41f8865b0c3243cc0b3820901fd00be006802e8073297410040358016000c00d802b001a2cac019c23905b62ca2018c00d0016006c0158594805f07e459340298006006c005802b000a2e4416d89e0800700a43058003008e207c01785f10c4e24244858f8910d6204c05780712242287c076800b043e3ecc0a586e5178100be40f802f001a2cc45a088e714f2258a017c00d1c6e20fa001c0290c16000c02380330be20f14313890b10d6204c713803502ca00c450f860b224217c4313890911363e2440f85fb001a00e4287803f1716149c36181ff0c3a23e45c3802f0bd100fe5c787691f4a2e1a01cc5f10016003410f8017027a2fcc03686f317d500c640f8aa90c16189c484889b0bf6002c15b8067151e070c0188aa50a4e187447c85e90cc200bc55040338006011c40f805d0052182c2fd800d1682143c31589091f12226c0198b3d0a4e01640e1861d11f217a459c802f81ee128c0174033801a1da47d28b38805f1bcc277402980a600cc023881f00520034002821f026a01fc0178bcd18262434084836d04ed00ce0298047004a00a62f8800515562e442878038804b0034005802f002f1b940ff81c307f60a241e58fb30776039c06a82f90051000e00680330c1600fc00b821f00d600941de85131e2a03bc45a85ed1c6e227400140258066182c01f801700d6087c00680610bda38dc61883eb004a24247c4900501490186019803f002e182c035800d16622ccc8948064802f018400b81350356))) (q (ReplayFast.packedGroup 4 0x257401281bd078a005c01483eb05de0db41584017800e206c0138001004207dc005801700350086005812100710076174803080370b5c01a401985c2002a00ac00100050046102800f8016001c0188465006a05c416e8036800b001447c400d8002002a002c3cf004200041fd82bd2036001400b8048800b0fec1e78021082e0af41dd82ed04720cbc00c801b04720f3c01082bd065e003416383cf00020fec197901b07760bb41238004801b0f3c4a885ff000d001620b8037003207fc0f083cf000e24d401e84f9000a27744968257001e0054006886d0021006e00087bd048e4384810866d13da201407885fb000a2cac00d802f10da007200cc02d00320ddc011403d8dbe2862009c0010409003e00781f70025000e001800a80430084361403b800600b2000c001057100e60008b5a806f00045c6403580022e8a019c001180500c60008bd8805f0004665402d80022eda015c001181100a60008bc8804f0004608402580022cfa011c001181d00760008ce280370004675401980022dd200ac001194d004e0008c5e8023000465e400f80023082006c001197d002e0008aa6801300045fd400780020102002c29905360a7c7474003809a00060008009000607e40024003800e000c5a58003001e17c406e40058006003c00285f1006e) (q (ReplayFast.packedGroup 3 0x401c881b0242009a000c01d103600740fb803b0602000400b80070bf200941e281bd0052002401387f507d62c744ae82e1006e0bbc003881f0dca0ac41b680228003000c000801f001d000600185fb002207dc000800b0026070c00a80270a4e187400285e9001200d4251850311dd004e0018575001f005400840038002004c001800e8027004c001c81f03ee00040128003002a00cc016881b16460024013800510d218546368034802300040084017802e008c01280290066223c01640178002028a00ac015006e000400c4015801200ac00380150bfe000440d86e5103e00b401380230de61fd401088a903ee) (ReplayFast.packedGroup 0 0x6801d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38438 : (runProg 6 (evenMask 217) (s38438,get4 s38438 0) p38438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u126 Z3198 126) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4223 u103 103),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1593 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),(R Z6559 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z173,Z3489,Z173,Z173⟩,⟨(R Z1041 u88 88),Z4664,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1844,(R Z5291 u103 103),Z1844,Z1844⟩,⟨(R u49 Z2586 49),Z6866,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z318,Z3738,Z318,Z318⟩,⟨Z1307,Z4849,Z1307,Z1307⟩,⟨Z2039,(R Z5590 u103 103),Z2039,Z2039⟩,⟨(R (R Z2834 u103 103) u120 120),Z7543,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4020 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1440,(R (R Z4955 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,Z3024⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4343,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5083 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6618,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3581,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1127,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1127,Z1127⟩,⟨(R Z1870 u98 98),Z5334,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u56 Z2646 56),Z7013,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z351 u103 103),Z3793,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1342,Z4891,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R Z5762 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7710,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4068 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z6198,Z2247,Z2247⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z971 83),Z4488,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1788,Z5154,Z1788,Z1788⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z266,Z3639,Z266,Z266⟩,⟨Z1190,Z4774,Z1190,Z1190⟩,⟨Z1946,Z5420,Z1946,Z1946⟩,⟨Z2681,Z7154,Z2681,Z2681⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨Z1360,(R (R Z4918 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2153,Z5899,Z2153,Z2153⟩,⟨Z2970,(R Z7761 u98 98),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4096 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6366,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3072⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3415,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1005,Z4596,Z1005,Z1005⟩,⟨Z1824,Z5207,Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6832,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3706,Z289,Z289⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4804,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1990,Z5488,Z1990,Z1990⟩,⟨(R u126 Z2778 126),Z7371,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨(R u83 Z1403 83),(R (R Z4937 u12 12) u76 76),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨Z2996,Z7801,Z2996,Z2996⟩⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3232 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4251,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1611 24),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2384 45),Z6574,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z180,Z3496,Z180,Z180⟩,⟨(R u93 Z1070 93),(R Z4708 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z5300,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6894,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z325,Z3758,Z325,Z325⟩,⟨Z1322,Z4865,Z1322,Z1322⟩,⟨Z2045,Z5640,Z2045,Z2045⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7688 u98 98),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z510,Z4047,Z510,Z510⟩,⟨Z1446,(R (R Z4959 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2232,Z6126,Z2232,Z2232⟩,Z3029⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3320,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z927,Z4360,Z927,Z927⟩,⟨Z1723,Z5096,Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u64 64),Z6638,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z4748 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u45 Z1885 45),Z5349,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2663,Z7120,Z2663,Z2663⟩⟩,⟨⟨(R u24 Z356 24),Z3800,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1347,(R (R Z4905 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z7734 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R (R Z4075 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1485 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2254,Z6214,Z2254,Z2254⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z981 83),Z4531,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1801,Z5164,Z1801,Z1801⟩,⟨(R u113 Z2511 113),Z6724,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z3645,Z270,Z270⟩,⟨(R Z1198 u88 88),Z4784,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1964,Z5436,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z7240,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3858,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1376,(R (R Z4923 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2159,Z5958,Z2159,Z2159⟩,⟨(R u126 Z2978 126),Z7772,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z671,(R (R (R Z4103 u12 12) u76 76) u112 112),Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6374,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z4620,Z1009,Z1009⟩,⟨Z1828,Z5229,Z1828,Z1828⟩,⟨(R u49 Z2532 49),(R Z6841 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4816,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨Z2787,Z7516,Z2787,Z2787⟩⟩,⟨⟨Z469,Z3970,Z469,Z469⟩,⟨Z1413,(R (R Z4941 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2205,Z6030,Z2205,Z2205⟩,⟨Z3005,Z7806,Z3005,Z3005⟩⟩,⟨⟨Z750,Z4156,Z750,Z750⟩,⟨(R u29 Z1565 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6535 u98 98),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3242 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,(R Z4284 u103 103),Z900,Z900⟩,⟨(R u80 Z1644 80),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2394 45),Z6590,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3547,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1083 93),(R (R Z4735 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z5317,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3762,Z332,Z332⟩,⟨Z1329,Z4873,Z1329,Z1329⟩,⟨Z2069,(R Z5680 u103 103),Z2069,Z2069⟩,⟨(R u56 Z2846 56),Z7697,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z525,(R (R Z4055 u12 12) u76 76),Z525,Z525⟩,⟨(R Z1462 u76 76),(R (R Z4965 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2238,Z6142,Z2238,Z2238⟩,Z3035⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u81 81),(R Z4392 u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1731,Z5131,Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z6662,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z255,Z3615,Z255,Z255⟩,⟨(R Z1145 u88 88),Z4757,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),Z5379,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,Z7137,Z2670,Z2670⟩⟩,⟨⟨(R u24 Z363 24),Z3827,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1352,(R (R Z4909 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u109 Z2128 109),(R Z5820 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R Z7739 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4080 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u12 12),(R Z6254 u98 98),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3055⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u83 (R Z986 u81 81) 83),Z4552,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1815,Z5177,Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6757,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3652,Z281,Z281⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4791 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z1973 u98 98),Z5454,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2734,Z7270,Z2734,Z2734⟩⟩,⟨⟨(R Z402 u88 88),Z3864,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u83 Z1388 83),(R (R Z4927 u12 12) u76 76),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R Z2184 u98 98),Z5986,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u126 Z2984 126),Z7777,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4112 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),Z6390,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3081⟩⟩,⟨⟨⟨Z141,Z3456,Z141,Z141⟩,⟨(R u83 Z1019 83),(R (R Z4632 u103 103) u112 112),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1832,Z5252,Z1832,Z1832⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z297,Z3725,Z297,Z297⟩,⟨(R u29 Z1267 29),Z4825,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2002,Z5541,Z2002,Z2002⟩,⟨(R u56 Z2793 56),(R Z7524 u98 98),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3988,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1422,(R (R Z4945 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2212,(R Z6062 u98 98),Z2212,Z2212⟩,⟨Z3009,Z7819,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z759 80),Z4180,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),(R Z6542 u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u126 Z3291 126) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4328,Z906,Z906⟩,⟨Z1659,Z5066,Z1659,Z1659⟩,⟨(R u45 Z2398 45),Z6603,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3568,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1107 24),(R (R Z4739 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1866 u98 98),Z5321,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6993 u98 98),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z347,Z3767,Z347,Z347⟩,⟨Z1335,(R Z4880 u103 103),Z1335,Z1335⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5718,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7706,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4060 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6158,Z2242,Z2242⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z967 83),Z4436,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1737,(R Z5140 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z6681,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z262,Z3620,Z262,Z262⟩,⟨(R u24 Z1158 24),Z4765,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,(R Z5394 u103 103),Z1937,Z1937⟩,⟨(R Z2677 u120 120),Z7148,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z3843,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1356,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1356,Z1356⟩,⟨Z2144,Z5840,Z2144,Z2144⟩,⟨Z2950,(R Z7744 u98 98),Z2950,Z2950⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4088 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2282,Z6274,Z2282,Z2282⟩,Z3062⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1001 24),(R Z4560 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,Z5193,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨(R u24 Z1212 24),Z4800,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1983,(R Z5473 u103 103),Z1983,Z1983⟩,⟨(R u126 Z2768 126),Z7313,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z4931 u12 12) u76 76),Z1396,Z1396⟩,⟨(R Z2188 u98 98),Z6001,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 Z2989 126),Z7797,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z712 80),Z4124,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5007 u12 12) u76 76) u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2315 109),Z6502,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3085 128)⟩⟩,⟨⟨⟨Z164,Z3463,Z164,Z164⟩,⟨Z1029,(R Z4648 u103 103),Z1029,Z1029⟩,⟨Z1836,Z5279,Z1836,Z1836⟩,⟨Z2575,Z6858,Z2575,Z2575⟩⟩,⟨⟨Z308,Z3732,Z308,Z308⟩,⟨(R u93 Z1292 93),Z4837,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2034,Z5571,Z2034,Z2034⟩,⟨Z2804,Z7539,Z2804,Z2804⟩⟩,⟨⟨Z502,Z4007,Z502,Z502⟩,⟨Z1431,(R (R Z4951 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨Z3018,Z7844,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z811 80),Z4200,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),(R Z6547 u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u126 Z3199 126) 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4224 u103 103),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u93 Z1594 93),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6562 u98 98),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z174,Z3491,Z174,Z174⟩,⟨Z1042,Z4672,Z1042,Z1042⟩,⟨Z1849,Z5295,Z1849,Z1849⟩,⟨(R u49 Z2587 49),Z6867,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z320,Z3739,Z320,Z320⟩,⟨Z1310,Z4852,Z1310,Z1310⟩,⟨(R u56 Z2040 56),Z5592,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2835 u120 120),Z7544,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4023,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1441,(R (R Z4956 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,Z3025⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,Z4344,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5089,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),Z6622,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R (R Z4744 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1871,(R Z5335 u112 112),Z1871,Z1871⟩,⟨(R u56 Z2647 56),Z7029,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,(R Z4895 u112 112),Z1343,Z1343⟩,⟨(R u45 Z2089 45),(R Z5780 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2907 49),Z7712,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z550,(R (R Z4071 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1476 29),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2248,Z6202,Z2248,Z2248⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 Z972 83),Z4515,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1789,Z5156,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6702,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨(R u83 Z1191 83),(R Z4776 u103 103),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1948,Z5425,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7165,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3855,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1364,(R (R Z4920 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2156,Z5935,Z2156,Z2156⟩,⟨(R u126 Z2973 126),Z7769,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4099 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6369,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R Z4603 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,Z5216,Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6833,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3707,Z290,Z290⟩,⟨(R u24 Z1218 24),(R Z4805 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1993,(R Z5489 u112 112),Z1993,Z1993⟩,⟨Z2779,Z7377,Z2779,Z2779⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u83 Z1404 83),(R (R Z4938 u12 12) u76 76),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2199,Z6014,Z2199,Z2199⟩,⟨Z2999,Z7803,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4144,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3234 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1617 24),(R (R Z5044 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2385 45),Z6578,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z183,Z3512,Z183,Z183⟩,⟨(R u93 Z1076 93),Z4728,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5302,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6897,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3759,Z328,Z328⟩,⟨Z1323,(R Z4868 u103 103),Z1323,Z1323⟩,⟨(R u56 Z2046 56),Z5642,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2839 u103 103),(R Z7689 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4048,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1450,(R (R Z4960 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2235,(R Z6130 u98 98),Z2235,Z2235⟩,Z3031⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z928,Z4368,Z928,Z928⟩,⟨Z1727,Z5108,Z1727,Z1727⟩,⟨(R (R Z2460 u16 16) u64 64),Z6642,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R (R Z4750 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1894,(R Z5355 u103 103),Z1894,Z1894⟩,⟨Z2664,Z7121,Z2664,Z2664⟩⟩,⟨⟨Z357,Z3803,Z357,Z357⟩,⟨Z1348,(R (R Z4906 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5802 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z7735 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R (R Z4076 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1486 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u83 (R Z983 u81 81) 83),Z4532,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1811,(R Z5165 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6740,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3647,Z275,Z275⟩,⟨(R u24 Z1203 24),Z4785,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1966,(R Z5438 u112 112),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z7265,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨(R Z1381 u19 19),(R (R Z4924 u12 12) u76 76),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R u126 Z2979 126),Z7773,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4104 u12 12) u76 76) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2300 45),Z6378,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3452,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R Z1013 u19 19),(R Z4623 u103 103),(R Z1013 u19 19),(R Z1013 u19 19)⟩,⟨Z1829,Z5234,Z1829,Z1829⟩,⟨Z2548,(R Z6842 u98 98),Z2548,Z2548⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨(R u24 Z1222 24),(R Z4818 u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1998,(R Z5500 u112 112),Z1998,Z1998⟩,⟨(R u56 Z2789 56),Z7517,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z476,(R (R Z3975 u12 12) u76 76),Z476,Z476⟩,⟨Z1414,(R (R Z4942 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z3006,Z7808,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z755 80),(R Z4160 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,(R Z6537 u98 98),Z2329,Z2329⟩,(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3244 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z4316,Z901,Z901⟩,⟨(R u128 Z1645 128),(R (R Z5055 u12 12) u76 76),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2395 45),Z6594,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z190,Z3550,Z190,Z190⟩,⟨(R Z1091 u81 81),(R (R Z4736 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1863,Z5318,Z1863,Z1863⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6984,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1330,Z4875,Z1330,Z1330⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5697,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7698,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z529,(R (R Z4056 u12 12) u76 76),Z529,Z529⟩,⟨(R Z1463 u76 76),(R (R Z4966 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,Z3037⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u81 81),Z4411,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1734,Z5135,Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z6666,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z256,Z3616,Z256,Z256⟩,⟨Z1146,Z4758,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5382 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2674,Z7145,Z2674,Z2674⟩⟩,⟨⟨(R u24 Z365 24),Z3829,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R (R Z4910 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2133,(R Z5822 u103 103),Z2133,Z2133⟩,⟨(R Z2942 u125 125),(R Z7741 u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4083 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,Z6258,Z2270,Z2270⟩,Z3056⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 (R Z988 u81 81) 83),Z4553,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1817 u103 103),Z5180,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z6795,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3654,Z282,Z282⟩,⟨(R u24 Z1209 24),Z4792,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1974,Z5464,Z1974,Z1974⟩,⟨(R u56 Z2737 56),Z7285,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u83 Z1391 83),(R (R Z4928 u12 12) u76 76),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2185,(R Z5990 u98 98),Z2185,Z2185⟩,⟨(R u126 Z2985 126),Z7779,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4117 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z6394,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3082⟩⟩,⟨⟨⟨Z147,Z3458,Z147,Z147⟩,⟨(R u83 Z1023 83),(R Z4639 u103 103),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1833,Z5257,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6853,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,Z3726,Z298,Z298⟩,⟨(R u93 Z1281 93),Z4826,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z5552,Z2030,Z2030⟩,⟨(R u56 Z2795 56),Z7531,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,⟨Z1424,(R (R Z4946 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2217,Z6066,Z2217,Z2217⟩,⟨Z3011,Z7823,Z3011,Z3011⟩⟩,⟨⟨Z776,Z4188,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),(R Z6543 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u126 Z3294 126) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4332,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5072,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6606,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z194,Z3570,Z194,Z194⟩,⟨(R u24 Z1108 24),(R (R Z4740 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1867 u98 98),Z5330,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2628,Z7009,Z2628,Z2628⟩⟩,⟨⟨(R Z348 u103 103),Z3773,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1336,(R Z4882 u103 103),Z1336,Z1336⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5724,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7707,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4061 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1471 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,Z6162,Z2243,Z2243⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z968 83),Z4472,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1765,Z5141,Z1765,Z1765⟩,⟨(R u49 Z2498 49),Z6682,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z263,Z3632,Z263,Z263⟩,⟨(R Z1174 u19 19),Z4767,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1940,(R Z5396 u103 103),Z1940,Z1940⟩,⟨Z2678,Z7149,Z2678,Z2678⟩⟩,⟨⟨(R Z375 u16 16),Z3847,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,(R (R Z4914 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2150,Z5851,Z2150,Z2150⟩,⟨Z2961,(R Z7748 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z618,(R (R (R Z4091 u12 12) u76 76) u103 103),Z618,Z618⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4990 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2289 u112 112),Z6278,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3066⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1002 24),(R Z4591 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5196,Z1821,Z1821⟩,⟨(R u49 Z2524 49),(R Z6829 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3675,Z286,Z286⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4801,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1984,(R Z5481 u103 103),Z1984,Z1984⟩,⟨(R u126 Z2769 126),Z7318,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u83 Z1400 83),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u126 Z2990 126),Z7798,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5009 u12 12) u76 76),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2317 109),Z6506,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3086⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3464,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨Z1837,Z5284,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6859,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3733,Z309,Z309⟩,⟨(R u93 Z1293 93),(R Z4841 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2035,(R Z5572 u112 112),Z2035,Z2035⟩,⟨Z2807,Z7540,Z2807,Z2807⟩⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,⟨(R Z1434 u12 12),(R (R Z4952 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨Z3020,Z7846,Z3020,Z3020⟩⟩,⟨⟨(R u80 Z817 80),Z4208,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6550 u98 98),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z4228,(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u93 Z1595 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,(R Z6563 u98 98),Z2382,Z2382⟩⟩,⟨⟨Z177,Z3493,Z177,Z177⟩,⟨(R u29 Z1051 29),(R Z4676 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z5297,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,Z3741,Z321,Z321⟩,⟨Z1311,Z4859,Z1311,Z1311⟩,⟨Z2041,Z5595,Z2041,Z2041⟩,⟨(R (R Z2836 u103 103) u120 120),Z7550,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z508 u76 76),Z4028,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1443,(R (R Z4957 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R Z4352 u112 112),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5090,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),Z6630,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3586,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z4745 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z5345,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2652,Z7087,Z2652,Z2652⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1344,Z4902,Z1344,Z1344⟩,⟨Z2107,(R Z5793 u103 103),Z2107,Z2107⟩,⟨Z2916,Z7725,Z2916,Z2916⟩⟩,⟨⟨Z551,(R (R Z4072 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1483 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2250,Z6206,Z2250,Z2250⟩,Z3048⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z979 83),Z4519,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1799,(R Z5157 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z6713,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3642,Z268,Z268⟩,⟨(R u83 Z1192 83),Z4781,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1953,Z5430,Z1953,Z1953⟩,⟨Z2705,(R Z7205 u98 98),Z2705,Z2705⟩⟩,⟨⟨Z386,Z3856,Z386,Z386⟩,⟨Z1367,(R (R Z4921 u12 12) u76 76),Z1367,Z1367⟩,⟨Z2157,Z5939,Z2157,Z2157⟩,⟨Z2975,Z7770,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4100 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),Z6370,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R Z4604 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,Z5221,Z1826,Z1826⟩,⟨(R u49 Z2530 49),(R Z6839 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4812,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1994,Z5493,Z1994,Z1994⟩,⟨(R u126 Z2780 126),Z7390,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z465,Z3886,Z465,Z465⟩,⟨(R u83 Z1406 83),(R (R Z4939 u12 12) u76 76),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨Z3002,Z7804,Z3002,Z3002⟩⟩,⟨⟨(R Z747 u16 16),Z4148,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),(R Z6533 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3235 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4256,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5046 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),Z6582,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z186,Z3519,Z186,Z186⟩,⟨(R u93 Z1077 93),(R (R Z4733 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5311,Z1854,Z1854⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6909,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z329,Z3760,Z329,Z329⟩,⟨Z1327,Z4869,Z1327,Z1327⟩,⟨(R u56 Z2047 56),Z5651,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2841 56),(R Z7690 u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R (R Z4051 u12 12) u76 76),Z512,Z512⟩,⟨Z1452,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1452,Z1452⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,Z3032⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,Z4380,Z929,Z929⟩,⟨Z1729,Z5109,Z1729,Z1729⟩,⟨(R (R Z2461 u16 16) u64 64),Z6654,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3613,Z244,Z244⟩,⟨(R Z1143 u88 88),Z4752,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5374 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,(R Z7129 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R u24 Z359 24),Z3823,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1349,(R (R Z4907 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5804,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z7737 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R (R Z4077 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1487 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2259,Z6226,Z2259,Z2259⟩,Z3052⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3372,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u83 (R Z984 u81 81) 83),(R Z4536 u112 112),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1813 u103 103),(R Z5166 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z6741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3649,Z276,Z276⟩,⟨(R u24 Z1204 24),Z4789,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1971 u98 98),Z5448,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2719 113),Z7268,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3861,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1382 u19 19),(R (R Z4925 u12 12) u76 76),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2178,Z5966,Z2178,Z2178⟩,⟨Z2982,Z7774,Z2982,Z2982⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4109 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3079 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1017 83),(R Z4624 u103 103),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1830,Z5248,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6848,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z295,Z3719,Z295,Z295⟩,⟨Z1254,Z4819,Z1254,Z1254⟩,⟨Z1999,Z5509,Z1999,Z1999⟩,⟨(R u56 Z2790 56),(R Z7522 u98 98),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z478,(R (R Z3976 u12 12) u76 76),Z478,Z478⟩,⟨Z1417,(R (R Z4943 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z3007,Z7810,Z3007,Z3007⟩⟩,⟨⟨(R u80 Z756 80),Z4164,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),(R Z6538 u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3245 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4320,Z903,Z903⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5058,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2396 45),Z6601,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3564,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1095,(R (R Z4737 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1864,(R Z5319 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6985,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z3764,Z340,Z340⟩,⟨Z1331,(R Z4876 u103 103),Z1331,Z1331⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5709 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7699,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z530,(R (R Z4057 u12 12) u76 76),Z530,Z530⟩,⟨(R Z1464 u76 76),(R (R Z4967 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z933 u81 81),Z4412,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1735,Z5137,Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6674,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z257,Z3618,Z257,Z257⟩,⟨(R Z1147 u88 88),(R Z4760 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5385 u112 112),Z1924,Z1924⟩,⟨(R Z2675 u120 120),Z7146,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨Z1354,(R (R Z4911 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2136,(R (R Z5823 u103 103) u112 112),Z2136,Z2136⟩,⟨Z2946,(R Z7742 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4084 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2271,Z6262,Z2271,Z2271⟩,Z3060⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4556,Z989,Z989⟩,⟨Z1818,Z5182,Z1818,Z1818⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6798,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z283,Z3668,Z283,Z283⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4798,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z1975 u98 98),(R Z5465 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2738 56),Z7311,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u83 Z1394 83),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2186 u98 98),Z5994,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2986,Z7780,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4119 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5005 u12 12) u76 76),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2313 109),(R Z6494 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3460,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u83 Z1024 83),(R Z4640 u103 103),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1834,(R Z5269 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z6856,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z3729,Z299,Z299⟩,⟨(R u93 Z1286 93),Z4827,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R Z5560 u103 103),Z2032,Z2032⟩,⟨(R u56 Z2796 56),Z7532,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z492,Z3996,Z492,Z492⟩,⟨Z1426,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1426,Z1426⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3012,Z7825,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z805 80),Z4196,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1581 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),(R Z6545 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3297 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z4336,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5074,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6610,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1109 24),(R (R Z4741 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1868 u98 98),Z5331,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2633 56),Z7011,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1337,Z4886,Z1337,Z1337⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5731 u103 103),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7708,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4064 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,Z6178,Z2244,Z2244⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z969 83),Z4480,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1770,Z5148,Z1770,Z1770⟩,⟨(R u49 Z2502 49),Z6683,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z264,Z3633,Z264,Z264⟩,⟨(R u83 Z1186 83),Z4770,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1943,(R Z5398 u112 112),Z1943,Z1943⟩,⟨(R Z2679 u120 120),Z7150,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z380,Z3850,Z380,Z380⟩,⟨Z1358,(R (R Z4915 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2151,(R Z5856 u112 112),Z2151,Z2151⟩,⟨Z2962,(R Z7751 u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6358,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R Z4592 u103 103),Z1003,Z1003⟩,⟨Z1822,(R Z5200 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z287,Z3680,Z287,Z287⟩,⟨(R u24 Z1215 24),Z4802,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1987,(R Z5482 u103 103),Z1987,Z1987⟩,⟨Z2770,(R Z7355 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u83 Z1401 83),(R (R Z4934 u12 12) u76 76),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2191,Z6003,Z2191,Z2191⟩,⟨(R u126 Z2991 126),Z7799,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z715,Z4132,Z715,Z715⟩,⟨Z1553,(R (R Z5011 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3087⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3465,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1031,(R Z4655 u112 112),Z1031,Z1031⟩,⟨Z1838,(R Z5285 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6863,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z310,Z3735,Z310,Z310⟩,⟨(R u93 Z1299 93),Z4842,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2036 56),Z5576,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2828,Z7541,Z2828,Z2828⟩⟩,⟨⟨Z504,Z4016,Z504,Z504⟩,⟨(R Z1437 u12 12),(R (R Z4953 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,Z3022⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4211,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R Z6554 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 (R u126 Z3196 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4244,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5041 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6570,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z179,Z3495,Z179,Z179⟩,⟨Z1065,Z4692,Z1065,Z1065⟩,⟨Z1851,(R Z5298 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z6893,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3756,Z323,Z323⟩,⟨Z1321,(R Z4860 u103 103),Z1321,Z1321⟩,⟨(R u56 Z2044 56),Z5608,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7559,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4040,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1444,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1444,Z1444⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4359,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5094 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6634,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R (R Z4746 u12 12) u76 76) u112 112),Z1139,Z1139⟩,⟨(R u45 Z1880 45),(R Z5347 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2662,Z7088,Z2662,Z2662⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1345,(R (R Z4904 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5799,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7733 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R (R Z4073 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1484 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,Z6210,Z2253,Z2253⟩,Z3049⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z980 83),(R Z4523 u103 103),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1800,Z5158,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z6723,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3644,Z269,Z269⟩,⟨(R u83 Z1193 83),Z4783,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1960,Z5434,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z7207,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3857,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1370,(R (R Z4922 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2158,Z5954,Z2158,Z2158⟩,⟨Z2976,Z7771,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4101 u12 12) u76 76) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6371,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3430,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1008 24),Z4612,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,Z5228,Z1827,Z1827⟩,⟨(R u49 Z2531 49),(R Z6840 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4815,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1995,Z5496,Z1995,Z1995⟩,⟨(R Z2783 u120 120),Z7514,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z466,(R Z3942 u103 103),Z466,Z466⟩,⟨Z1409,(R (R Z4940 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2204,Z6022,Z2204,Z2204⟩,⟨Z3003,Z7805,Z3003,Z3003⟩⟩,⟨⟨(R Z748 u16 16),Z4152,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),(R Z6534 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3237,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z894,Z4265,Z894,Z894⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2393 45),Z6586,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3540,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1082 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z5313,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z6948,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,⟨Z1328,Z4870,Z1328,Z1328⟩,⟨(R u56 Z2050 56),Z5674,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7691 u98 98),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z524,(R (R Z4052 u12 12) u76 76),Z524,Z524⟩,⟨Z1454,(R (R Z4963 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,Z3033⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z930 u81 81),Z4388,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1730,Z5114,Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z6658,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨(R Z1144 u88 88),Z4756,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5377 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,(R Z7130 u98 98),Z2669,Z2669⟩⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,⟨Z1350,(R (R Z4908 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z5806,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7738 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,(R (R Z4079 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2266 u12 12),Z6238,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3054⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨(R u83 (R Z985 u81 81) 83),Z4543,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1814 u103 103),Z5175,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z6744,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z277,Z3651,Z277,Z277⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4790,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z1972 u98 98),Z5453,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2731 u125 125),Z7269,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u80 Z397 80),Z3863,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1383,(R (R Z4926 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2183 u98 98),Z5974,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u126 Z2983 126),Z7776,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4111 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5002 u12 12) u76 76),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2302 45),Z6386,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3455,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1018 83),(R Z4628 u103 103),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1831,Z5251,Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3722,Z296,Z296⟩,⟨(R u29 Z1255 29),Z4823,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z5514,Z2001,Z2001⟩,⟨(R u56 Z2792 56),(R Z7523 u98 98),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z481 u12 12),Z3984,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1420,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1420,Z1420⟩,⟨Z2211,Z6058,Z2211,Z2211⟩,⟨Z3008,Z7818,Z3008,Z3008⟩⟩,⟨⟨(R u80 Z758 80),Z4168,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),(R Z6541 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3263 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,Z4324,Z904,Z904⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5065 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2397 45),Z6602,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3566,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1098 24),(R (R Z4738 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1865 u98 98),Z5320,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6987,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z343,Z3765,Z343,Z343⟩,⟨Z1333,(R Z4877 u103 103),Z1333,Z1333⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5717 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7705,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z531,(R (R Z4059 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1465 u76 76),(R (R Z4968 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),Z4420,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1736,Z5139,Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6678,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z261,Z3619,Z261,Z261⟩,⟨Z1148,Z4761,Z1148,Z1148⟩,⟨Z1936,(R (R Z5392 u103 103) u112 112),Z1936,Z1936⟩,⟨(R Z2676 u120 120),Z7147,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3840,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1355,(R (R Z4912 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2138,(R Z5827 u103 103),Z2138,Z2138⟩,⟨Z2949,(R Z7743 u98 98),Z2949,Z2949⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4087 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,Z3061⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1000 24),(R Z4559 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1819,Z5191,Z1819,Z1819⟩,⟨Z2522,Z6799,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3671,Z284,Z284⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4799,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z1976 u98 98),Z5467,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2750 56),Z7312,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u83 Z1395 83),(R (R Z4930 u12 12) u76 76),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2187 u98 98),Z5998,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2988,Z7789,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4120 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2314 109),Z6498,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3462,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u83 Z1025 83),(R Z4647 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1835,Z5276,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3730,Z300,Z300⟩,⟨(R u93 Z1287 93),(R Z4830 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2033 56),(R Z5565 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2797 56),Z7537,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z495,Z4004,Z495,Z495⟩,⟨Z1428,(R (R Z4949 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨Z3015,Z7835,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z806 80),Z4199,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),(R Z6546 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u126 Z3303 126) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z4340 u103 103),Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5079,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),Z6614,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1111 24),(R (R Z4742 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1869,(R Z5332 u103 103),Z1869,Z1869⟩,⟨(R u56 Z2645 56),Z7012,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z350 u103 103),Z3780,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1341,Z4888,Z1341,Z1341⟩,⟨Z2083,(R Z5753 u103 103),Z2083,Z2083⟩,⟨Z2893,Z7709,Z2893,Z2893⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4065 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2245,(R Z6194 u98 98),Z2245,Z2245⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z970 83),(R Z4484 u103 103),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1787,Z5150,Z1787,Z1787⟩,⟨(R u49 Z2505 49),Z6690,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z265,Z3635,Z265,Z265⟩,⟨(R u83 Z1187 83),Z4772,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1945,(R Z5409 u112 112),Z1945,Z1945⟩,⟨(R Z2680 u120 120),Z7153,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3852,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1359,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1359,Z1359⟩,⟨Z2152,Z5879,Z2152,Z2152⟩,⟨(R Z2968 u62 62),(R Z7752 u98 98),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4095 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6362 u98 98),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z4595,Z1004,Z1004⟩,⟨Z1823,(R Z5203 u112 112),Z1823,Z1823⟩,⟨(R u49 Z2526 49),Z6831,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3684,Z288,Z288⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4803,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1989,(R Z5487 u103 103),Z1989,Z1989⟩,⟨(R u126 Z2777 126),Z7370,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z4936 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2197,Z6006,Z2197,Z2197⟩,⟨Z2992,Z7800,Z2992,Z2992⟩⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3488,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1035,(R Z4656 u112 112),Z1035,Z1035⟩,⟨Z1839,(R Z5286 u103 103),Z1839,Z1839⟩,⟨(R u49 Z2578 49),Z6865,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z315,Z3737,Z315,Z315⟩,⟨(R Z1304 u81 81),Z4848,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2038 56),Z5589,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2831,Z7542,Z2831,Z2831⟩⟩,⟨⟨Z505,(R Z4019 u103 103),Z505,Z505⟩,⟨(R Z1438 u12 12),(R (R Z4954 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,Z3023⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z4220,(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u93 Z1592 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6558 u98 98),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u128 (R u126 Z3197 126) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38438 ok38438)
