import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34878 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440927) (lf 7674728318260832927758) (lf 155653)) (node (lf 6510092319) (lf 954873077803057219) (lf 6510092319) (lf 6510092319)) (node (lf 581699) (lf 7084369473998944649260) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1130533258775068692) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3539287) (lf 891795195497594902) (lf 110511187370119)) (node (lf 59926403964965) (lf 8855148807692109463576) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 7896161322331974303790) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 10201096216) (lf 8560181064089500958776) (lf 29139004497941)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 117659958689846) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 8781325793804024987656) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910037) (lf 1134993975838007326) (lf 1098987168514900038) (lf 1677910037)) (node (lf 1548459) (lf 6715398556030482104350) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 8855446078252865290324) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 1153055654153191432) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1153035863346249742) (lf 1335443)) (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1130517866685792292) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3178857) (lf 1153055655092715542) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 7527136372163099492404) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 138005219033176) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525703317) (lf 878297595318222876) (lf 1153049060304551992) (lf 117108525703317)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 117660629778496) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952529) (lf 1153012773199069192) (lf 17248952529) (lf 17248952529))) (node (node (lf 5973155865) (lf 864786796906020910) (lf 1098992666073038928) (lf 5973155865)) (node (lf 4362575917) (lf 9297969747952281223198) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 882790748243132424) (lf 778267) (lf 778267)) (node (lf 1711436585663037500) (lf 7674584201973245181964) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 1153056754067488782) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 963886879429279828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 9298239971626505338924) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3449251) (lf 8781587017975575740452) (lf 1171471)) (node (lf 1433773) (lf 112160387203096) (lf 1433773) (lf 1433773)) (node (lf 114912724082829) (lf 116560312827956) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 140754334629998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650343447) (lf 1080949679992627228) (lf 9076689904751377694788) (lf 30238650343447)) (node (lf 35737953558581) (lf 7527172387765978988572) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 123158724870216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 8781532959386884407304) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302683) (lf 1080962874132160564) (lf 1071984262045827160) (lf 1302683)) (node (lf 12684992669) (lf 9298023791147809767454) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1130538755527983112) (lf 1663131) (lf 1663131)) (node (lf 141304224686273) (lf 9076689873965052117004) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 1098959680724205588) (lf 4765048839)) (node (lf 1515657) (lf 85772107743256) (lf 1515657) (lf 1515657)) (node (lf 57729259986953) (lf 8855301942174068244526) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 138001863344196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 663567) (lf 3473791) (lf 9002902911963730853926) (lf 663567)) (node (lf 12282388627) (lf 6420178592157042720796) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 7231763262812585050120) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 900806791725080606) (lf 9003056050843736145988) (lf 118207768879239)) (node (lf 12953526453) (lf 8855392004271011168284) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 8265096220299510841420) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896951) (lf 9002947931467330224136) (lf 7986896951) (lf 7986896951))) (node (node (lf 86441664369572064459407374) (lf 13087801408) (lf 1153055660595642472) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130504671069667342) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 1153056753933271052) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 9002893891570336563214) (lf 1106053)) (node (lf 532509) (lf 1080973869248479299) (lf 532509) (lf 532509)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 137998776336406) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490004101) (lf 3473755) (lf 8560226081394077073430) (lf 13490004101)) (node (lf 11068532857727317475340) (lf 7379472332187444281368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 8265105211006091182126) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 138002668650576) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 1080953530968047640) (lf 8707800052675719594040) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 9297933718055750565916) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430984) (lf 8265105215404137693238) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194345) (lf 7231862342004387381256) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410071) (lf 900827139401121836) (lf 8781695123058330501190) (lf 3825410071)) (node (lf 1564843) (lf 7822203200455068467230) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 9298167937122211463254) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 8707502790911056789516) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 872488965) (lf 3375413) (lf 1107963581578280974) (lf 872488965)) (node (lf 10773132750418740527108) (lf 14362632278) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 116559775957036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 828752497295687716) (lf 81000834017453136196747268)) (node (lf 11142112669538808283150) (lf 7084369463003828371480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 8855301945472603127860) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 878307490923020316) (lf 9003083065844430651448) (lf 99516339626117)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 7896161332227578953792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 828737104132898824) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 954858784151855150) (lf 8781695128555888640080) (lf 101715094462601)) (node (lf 4094074909) (lf 7822239229252087496734) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 936833943771676680) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 9076545758776975998988) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 8707691946493453205524) (lf 11074183301)) (node (lf 100617059360903) (lf 1135023665269669972) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7084369475098456277038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 138001058037816) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3219847) (lf 1044925280483475492) (lf 96217938911367)) (node (lf 1974447) (lf 117657945423896) (lf 1974447) (lf 1974447)) (node (lf 121510062301381) (lf 138550545711156) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 140753998102555) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836371463) (lf 1135014318951071772) (lf 8707800059272789360708) (lf 47830836371463)) (node (lf 4362543159) (lf 112160655638556) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 8855392028460266979400) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 7674737322161552801800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946329101) (lf 900819985864613942) (lf 1099008059235991640) (lf 1946329101)) (node (lf 4362592311) (lf 7896125284738862252062) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 698136016963354636) (lf 6510321741) (lf 6510321741)) (node (lf 141304157569216) (lf 9076734909961325903884) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 1153051256911921172) (lf 13355786375)) (node (lf 1044936279761125512) (lf 8855139800492854706200) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 8265042160611307880494) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535))) (node (node (lf 663561) (lf 734173610880778264) (lf 1044926379995103270) (lf 663561)) (node (lf 31339638579237) (lf 7379409283991684235292) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 9298023804341949300790) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268718) (lf 9002650693891923230728) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118209782145171) (lf 10940039198) (lf 1153051260133146692) (lf 118209782145171)) (node (lf 864792845495992472) (lf 9298239962830412316700) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1062924286098604040) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459926) (lf 963875879145463872) (lf 9076897092324469669996) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 9298167906335885885470) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353229) (lf 137998239465486) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 738668410120208398) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 891790797451083790) (lf 1597573)) (node (lf 794649) (lf 1135017070347386952) (lf 794649) (lf 794649)) (node (lf 46734412161093) (lf 9298023798844391161900) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 140754333909014) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1006739467) (lf 3408225) (lf 1044917583902081046) (lf 1006739467)) (node (lf 11611234445) (lf 8855211858086892765208) (lf 11611234445) (lf 11611234445)) (node (lf 936859236700815496) (lf 9298239972726016966702) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789404873) (lf 1130533262801600592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 1044936275599753272) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 95667980976156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 8265042170506912530496) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 9076536749378697986056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677893641) (lf 963864884029186092) (lf 1153051260267364422) (lf 1677893641)) (node (lf 1466523) (lf 6715425577628246376478) (lf 1466523) (lf 1466523)) (node (lf 6510288921) (lf 698139315229851656) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862825528) (lf 8707529812508821061644) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1153049057485979662) (lf 2483134469)) (node (lf 12148121765) (lf 15033172035) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 138550008840236) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3408241) (lf 1153029267752779812) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 8264961083723387158552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 8265042163909842763828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1071986464089030764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 918841536836894748) (lf 1153055657374416952) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 9297978754052024352796) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 9298122889031309770816) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 864790088998453300) (lf 9076861048134287851600) (lf 101165338640532)) (node (lf 8389107741) (lf 9297978755151535980574) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 1044920334828765192) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 8707691942095406694412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8560172037099036901396) (lf 1006706695)) (node (lf 1515687) (lf 1080987063388209219) (lf 1515687) (lf 1515687)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1130534360702631992) (lf 15638241477) (lf 15638241477))) (node (node (lf 95668115988618) (lf 3441021) (lf 1153056755543883812) (lf 95668115988618)) (node (lf 16174817453) (lf 7896161310237346398232) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323533) (lf 9298113875234985246772) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167084) (lf 7674476113383164837896) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546404981246148614) (lf 783715955963707422) (lf 1153035866970128452) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 8855355975473992138780) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 9298167929425630068808) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 8781541966586139164680) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 846763051944411276) (lf 963870381587324982) (lf 140753461166168) (lf 846763051944411276)) (node (lf 4228309039) (lf 116558836432926) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1130512367516958732) (lf 8389369941) (lf 8389369941)) (node (lf 1157563658807279808) (lf 1098955282677694476) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 7305658333195195957270) (lf 11208417415)) (node (lf 11745468587) (lf 6641539518842936737816) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 7822338317239982850094) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 108862053744710) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 64325255864357) (lf 7895918118056491204636) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 8265042165009354391606) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 6789068426640514777096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 954849988058832926) (lf 8560226107782356140102) (lf 118209782145159)) (node (lf 499739) (lf 7379472335485979164702) (lf 499739) (lf 499739)) (node (lf 1108003719927611542) (lf 131955623329876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805928259766) (lf 140746615881736) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253981) (lf 1080969474624847936) (lf 1153056760912593012) (lf 253981)) (node (lf 141300197744825) (lf 8264925065921484406828) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338135) (lf 1130534357884059662) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 7231952417295469838350) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 8560226076996030562318) (lf 1597575)) (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1130511269615927332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3514795) (lf 9076843001849941131286) (lf 11476787339)) (node (lf 15906218149) (lf 95667712540696) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 7822239241346715402292) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 129752774836312) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670547) (lf 774704902311346204) (lf 1107986671322464312) (lf 117108525670547)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 7674593206973476683784) (lf 16175177937) (lf 16175177937))) (node (node (lf 48929945329673) (lf 1080971124496269356) (lf 1153056757825585222) (lf 48929945329673)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 675616915825278988) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9076870019049658892302) (lf 4630814725)) (node (lf 1368103) (lf 16107724912) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8265105209906579554348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 3252619) (lf 1153030367264423972) (lf 918820095354028164)) (node (lf 16040452239) (lf 9298023787849274884120) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939107644646129676) (lf 7822338320538517733428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 1108015261108060268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 954848888547205148) (lf 8560181070686570725444) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 7822284264148849655836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 8855355999663247949896) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 7674728314962298044424) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 954862087988478004) (lf 9076897076931306881104) (lf 1269787)) (node (lf 16980123837) (lf 7822284265248361283614) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1071941932593037320) (lf 1728715) (lf 1728715)) (node (lf 210014640521278) (lf 8560172032700990390284) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 8707800032884510294036) (lf 2617368583)) (node (lf 1515685) (lf 5829873772398985314328) (lf 1515685) (lf 1515685)) (node (lf 57729796874311) (lf 7527136368864564609070) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901))) (node (node (lf 122893) (lf 3359103) (lf 7674728331454972461094) (lf 122893)) (node (lf 3691421747) (lf 8855446045267516456984) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 9298239976024551850036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 9002641686692668473352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87421443301511) (lf 819741998096760862) (lf 1098986069003272260) (lf 87421443301511)) (node (lf 101717107974297) (lf 123155772080156) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215052822) (lf 123158993305676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041811574325428) (lf 936823495189987336) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117414155484147122316) (lf 918839888039215168) (lf 9003074085033454960744) (lf 8117414155484147122316)) (node (lf 516143) (lf 138549069316126) (lf 516143) (lf 516143)) (node (lf 8389369885) (lf 1062934733606715404) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9076861010750892507148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 1153022669743390742) (lf 4899020805)) (node (lf 15771984011) (lf 86871619387416) (lf 15771984011) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 117659421818926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 8707746009480191049784) (lf 14161207443)) (node (lf 101716973740181) (lf 6420241642551826022428) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 7822338321638029361206) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662171728) (lf 6124994647185017716744) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026202252887867526) (lf 1080953531370700830) (lf 1153035867104346182) (lf 7896026202252887867526)) (node (lf 417835) (lf 7895981169550786134046) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 138552827412566) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 1153051256106614792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362330137) (lf 918844288233209928) (lf 4362330137) (lf 4362330137)) (node (lf 17248559293) (lf 7822230229749414133804) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 1130512368053829652) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 9002839848374808018958) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 882783598196326414) (lf 155655)) (node (lf 237593) (lf 954873085252239432) (lf 237593) (lf 237593)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130538756333289492) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3359067) (lf 8560181045397803286550) (lf 13490004103)) (node (lf 59926403915789) (lf 9297870665461944008728) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 8265096203806836424750) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 140754334302278) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 13087473688) (lf 1153030368606601272) (lf 46731190542357)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 123157516910646) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175194349) (lf 9002686722688942260232) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 1135014319085289502) (lf 1107994367903858758) (lf 13745439023113)) (node (lf 1548443) (lf 7084333437505344225310) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 9298167936022699835476) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 1153056753664835592) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597587) (lf 3359023) (lf 1044913185855569934) (lf 1597587)) (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7896125292435443646508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 137999715860516) (lf 1876131) (lf 1876131))) (node (node (lf 3020136461) (lf 3211625) (lf 1153056754604359702) (lf 3020136461)) (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 105565196386356) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 17181925464) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190661) (lf 819740898585133084) (lf 9003074058645175894072) (lf 99516071190661)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 123158187999296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 11678277678) (lf 1107999865461997648) (lf 48932092846089)) (node (lf 4362575901) (lf 7084369466302363254814) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1130511267736879112) (lf 680011) (lf 680011)) (node (lf 1711436585662906428) (lf 738667310608580620) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 675621313871790100) (lf 10000375941)) (node (lf 12282355879) (lf 963886874261880899) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575462789314) (lf 7084360467899201519662) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 140754334040102) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3506553) (lf 9002947946860493013028) (lf 3154370575)) (node (lf 12953444525) (lf 8855355973274968883224) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 117659824472116) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1130538762775740532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836387863) (lf 1080971123422527516) (lf 1153030369411907652) (lf 47830836387863)) (node (lf 31339772813337) (lf 109961632350236) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 131954818023496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576181) (lf 9002893888271801679880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 1099005860212703320) (lf 1269907)) (node (lf 16980091053) (lf 109961766567966) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 140746615382024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 936825694213242892) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 8781695095570539806740) (lf 9597689991)) (node (lf 1908921) (lf 7822122132363240767512) (lf 1908921) (lf 1908921)) (node (lf 48933703852101) (lf 9298023799943902789678) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1044942876092203076) (lf 1892455) (lf 1892455))) (node (node (lf 106505) (lf 3506559) (lf 936839987864404006) (lf 106505)) (node (lf 16308953267) (lf 6641539521041959993372) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 7896071254737473241142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 639585919782993928) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118209782161559) (lf 918823944785068062) (lf 9076843027138708570180) (lf 118209782161559)) (node (lf 106115288703129) (lf 9298113862040845713436) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 8855392030659290234956) (lf 135804653068487) (lf 135804653068487)) (node (lf 974935) (lf 9076734907762302648328) (lf 974935) (lf 974935))) (node (node (lf 105014031999119) (lf 954868685058244672) (lf 1153056760107286632) (lf 105014031999119)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130511268139532302) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 7674521152677973508110) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 9076680867865308987406) (lf 1138821)) (node (lf 794653) (lf 1080973874818842696) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 1130531059885998102) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 3490139) (lf 8781587010278994346006) (lf 13490135177)) (node (lf 11068532865973856059404) (lf 94568200896536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 8855401021365870575662) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161893) (lf 1044949473161969744) (lf 7584161893) (lf 7584161893))) (node (node (lf 83418980840616371656237074) (lf 1080947480969371672) (lf 8781587028970692018232) (lf 83418980840616371656237074)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 8855401025763917086774) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952559) (lf 7305649318299359805448) (lf 17248952559) (lf 17248952559))) (node (node (lf 5972893719) (lf 918841537910636588) (lf 9076843028238220197958) (lf 5972893719)) (node (lf 1564827) (lf 7895990176750040891422) (lf 1564827) (lf 1564827)) (node (lf 5973385289) (lf 9298240000213807661152) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 8781289767206029213708) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 140747018534926) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 14362001475) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 117659287601196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3285391) (lf 7674728330355460833316) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 7379517368183718068248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 900805692213452828) (lf 9076870042139403075640) (lf 117108525670533)) (node (lf 135802102669479) (lf 7822239228152575868956) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 8265096213702441074752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 8560117987306438590472) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 1080971124630487086) (lf 9003056057440805912656) (lf 101715094446217)) (node (lf 8389107765) (lf 7896026205547059920926) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 7231952416195958210572) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 7379517380278345973806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1130531062167699512) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3375485) (lf 8707908128071660404772) (lf 783713206178758790)) (node (lf 16174817455) (lf 123155503644696) (lf 16174817455) (lf 16174817455)) (node (lf 130306155323589) (lf 7896161325630509187124) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 140754334695542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 774708756708950046) (lf 8781587035567761784900) (lf 47832447049751)) (node (lf 3825655833) (lf 7822338307344378200092) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 9298113886230101524552) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 891787498916200456) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 1108015258624950360) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 8265060166213724373022) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 141304157438144) (lf 1044912086343942156) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1153055654958497812) (lf 10134610055)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130538759554515012) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080049508360) (lf 711652308504789016) (lf 9076861025044543668262) (lf 1225023080049508360)) (node (lf 31339638579221) (lf 7526983236581629083676) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448841) (lf 109963377180726) (lf 5436448841) (lf 5436448841)) (node (lf 131957436235950) (lf 9076437670186895654920) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488007) (lf 10603749406) (lf 1153055658179723332) (lf 100615985488007)) (node (lf 516157) (lf 6641602572536254922782) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 9298167931624653324364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 1071931485487562760) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581552459918) (lf 963877535526600768) (lf 1153055660864077932) (lf 999903581552459918)) (node (lf 1581121) (lf 9298239963929923944478) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130531059349127182) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7231871352502177021966) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 8560181040999756775438) (lf 1138823)) (node (lf 6510092313) (lf 13690830915) (lf 6510092313) (lf 6510092313)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1130494776941264932) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3440993) (lf 1071939182068957206) (lf 9597722763)) (node (lf 130303739125901) (lf 9297933715856727310360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 7084369478396991160372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 1071971067906097179) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 711654507528044572) (lf 1062950674377670712) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 8855337980866691924032) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 1153011673687425032) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410069) (lf 1008900880973979692) (lf 9076870049835984470086) (lf 3825410069)) (node (lf 2056371) (lf 7084360459103108497438) (lf 2056371) (lf 2056371)) (node (lf 5973286937) (lf 1130484879457419272) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338862694456) (lf 9002677717688710758412) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 12148056197) (lf 15033983072) (lf 12148056197) (lf 12148056197)) (node (lf 47833655336967) (lf 7896161321232462676012) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990851) (lf 1130504672680280102) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3457393) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 11745452175) (lf 105563317338136) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 8855337974269622157364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1130534364192292972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822122132367603810436) (lf 10940022812) (lf 1153056756886061112) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 7379562406379015110684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679221) (lf 9076626821371245559816) (lf 7852679221) (lf 7852679221))) (node (node (lf 828746454143238280) (lf 918833285130903604) (lf 1153051260938453072) (lf 828746454143238280)) (node (lf 12953559221) (lf 7379562407478526738462) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1130531058946473992) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 7305793435686459179020) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 891794095985967124) (lf 1543577607)) (node (lf 1368201) (lf 1135030259721961539) (lf 1368201) (lf 1368201)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130537659237564472) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988614) (lf 3473789) (lf 7305739406784581795878) (lf 95668115988614)) (node (lf 1974465) (lf 8855392002071987912728) (lf 1974465) (lf 1974465)) (node (lf 130306960629957) (lf 8265105214304626065460) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 630578720528236552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301523) (lf 878297595452440606) (lf 1044942872669519940) (lf 87421443301523)) (node (lf 11511056563710617616408) (lf 9298077833243826683932) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103367511432038939215151174) (lf 9298239987019668127816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 9002902895471056437256) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 990878240020267148) (lf 963877534855512118) (lf 1108019656671527000) (lf 990878240020267148)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 85221547114508) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 1107962482066653196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 1153012774138593302) (lf 13355901063)) (node (lf 11611234443) (lf 7084261376612771282968) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8265060175009817395246) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 138001997561926) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 666607517547266056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6715326495144419672198) (lf 963859941058854942) (lf 8781587036667273412678) (lf 6715326495144419672198)) (node (lf 516147) (lf 7527046288075924013086) (lf 516147) (lf 516147)) (node (lf 1108007568553853078) (lf 138552693194836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805928128694) (lf 9076842994153359736840) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 4362330141) (lf 1080969471201927232) (lf 4362330141) (lf 4362330141)) (node (lf 17248559295) (lf 7084360466799689891884) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 140754333843470) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 7674674275065304383502) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 8781587005880947834894) (lf 1204363)) (node (lf 352291) (lf 963882476215304259) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 8855337969871575646252) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 891802896575283236) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3162467) (lf 1153049058022850582) (lf 13624270987)) (node (lf 12684992653) (lf 7822203197156533583896) (lf 12684992653) (lf 12684992653)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 138004547862616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283283) (lf 878296495806578716) (lf 8781695115361749106744) (lf 117110136283283)) (node (lf 34638441930791) (lf 98966515908636) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929188018558074372242) (lf 8855355995265201438784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314385) (lf 747672310840082440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48932092846101) (lf 1135001672419401772) (lf 1044949469739286608) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 7822230222052832739358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 1130494775062216712) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 8707538819708075819020) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 1153052356020912142) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 16912769148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 8855401020266358947884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1130531060959739942) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3375481) (lf 936838888352776228) (lf 918828891447050372)) (node (lf 96218744414351) (lf 109961363914776) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 7896125296833490157620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 1130538762238869612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957885309060) (lf 963856087936163868) (lf 8707755023276515573828) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 9298077857433082495048) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 882780299661443080) (lf 7852564533) (lf 7852564533))) (node (node (lf 237595) (lf 954870335466537012) (lf 1153055658985029712) (lf 237595)) (node (lf 12685058221) (lf 7896071241543333707806) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1098963530357309448) (lf 2056403) (lf 2056403)) (node (lf 210014103650366) (lf 7674737324360576057356) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 9076734914359372414996) (lf 4764852231)) (node (lf 1351817) (lf 6346382606463792283672) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 105564793733166) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435940877) (lf 3383707) (lf 882796792335859750) (lf 5435940877)) (node (lf 12282405043) (lf 9298167903037351002136) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 7379562420672666271798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 9076428662987640897544) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 864780749256523806) (lf 1107993268392230980) (lf 100615985504407)) (node (lf 12953526455) (lf 131951865233436) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 131955086458956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 918839882200670272) (lf 9076861061328427384936) (lf 1302559)) (node (lf 516127) (lf 7896161313535881281566) (lf 516127) (lf 516127)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 1153051256375050252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899151881) (lf 3408215) (lf 882787996242837526) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 7822131139562495524888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 123156980039726) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 900803493190197272) (lf 1153029269094957112) (lf 14161436819)) (node (lf 134702591025331) (lf 6641602571436743295004) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 7896125297933001785398) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 7305586267904576503816) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551489900678) (lf 1080950779504255006) (lf 1044943972181147718) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 8264916051025648255006) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401685) (lf 131956428636256) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 9076870015751124008968) (lf 7986913385) (lf 7986913385))) (node (node (lf 6509813785) (lf 13423108168) (lf 6509813785) (lf 6509813785)) (node (lf 17248559289) (lf 8264952087519248678956) (lf 17248559289) (lf 17248559289)) (node (lf 778271) (lf 137998642118676) (lf 778271) (lf 778271)) (node (lf 3277079) (lf 9076626824669780443150) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3178789) (lf 8560172033800502018062) (lf 155659)) (node (lf 4362313753) (lf 963880277192015939) (lf 4362313753) (lf 4362313753)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 1130494776001740822) (lf 6510288977) (lf 6510288977))) (node (node (lf 10268778629) (lf 3391835) (lf 1153030366324899862) (lf 10268778629)) (node (lf 11068316684945203691532) (lf 6641602569237720039448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 8855392014166615818286) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 114355115524123) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 954846689523949592) (lf 936849883469054008) (lf 46732801155093)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 131953610063926) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363561) (lf 9076473698983914684424) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945346069) (lf 864785697394393132) (lf 140750776631366) (lf 48929945346069)) (node (lf 2056381) (lf 7527055295275178770462) (lf 2056381) (lf 2056381)) (node (lf 5973401625) (lf 9298239993616737894484) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 6789041407241773760524) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 1071934784022446094) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135019269370642508) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8265060173910305767468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1130531060825522212) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3309929) (lf 7674593222366639472676) (lf 5167620109)) (node (lf 61026049810471) (lf 98966247473176) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 7822284277342989189172) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 1062977065811017832) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 864780749122306076) (lf 9076861034940148318264) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 7084369465202851627036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 131954281152576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 7305739390291907379208) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 11677491246) (lf 140751447720016) (lf 84122774184073)) (node (lf 8389140541) (lf 7527091324072197799966) (lf 8389140541) (lf 8389140541)) (node (lf 12765570287955020955674) (lf 891797947497889800) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585126035516) (lf 9076536751577721241612) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 12282290311) (lf 1008922871206674499) (lf 12282290311) (lf 12282290311)) (node (lf 963880284776317062) (lf 98967723868206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 1130511270958104632) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 9076734923155465437220) (lf 9961448981879698046982)) (node (lf 16174669997) (lf 9298077831044803428376) (lf 16174669997) (lf 16174669997)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 140753863868443) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 1134996726765027356) (lf 936856480538820676) (lf 47832447000599)) (node (lf 3825655861) (lf 8855337961075482624028) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 138551887888456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 9076680864566774104072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269899) (lf 864791188510081078) (lf 1108013059601662040) (lf 1269899)) (node (lf 16980091037) (lf 112160789856286) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 140747891343368) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 8560226075896518934540) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 9003056024455457079316) (lf 10134560903)) (node (lf 1908873) (lf 7895909108658213191704) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 109962840309806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1130531062973005892) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435924489) (lf 3539327) (lf 8560226090190170095654) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 6715326497336932417564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 8707502788712033533960) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488019) (lf 918821190502998046) (lf 1153049061109858372) (lf 100615985488019)) (node (lf 12416622745) (lf 8855401011470265925660) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 9298113888429124780108) (lf 122609976533143) (lf 122609976533143)) (node (lf 974903) (lf 1153035862943596552) (lf 974903) (lf 974903))) (node (node (lf 855771350710796430) (lf 954868679756505152) (lf 9076870070726705397868) (lf 855771350710796430)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9076473702282449567758) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1153029266276384782) (lf 1204357)) (node (lf 6510092317) (lf 1135017068199903304) (lf 6510092317) (lf 6510092317)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1062934734277804054) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803497552822404) (lf 3318163) (lf 9076734915458884042774) (lf 900803497552822404)) (node (lf 11068532865973856010252) (lf 7822194189957278826520) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 8855446057362144362542) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161865) (lf 1130531063778312272) (lf 7584161865) (lf 7584161865))) (node (node (lf 83418980840614172431630340) (lf 1134996726496591896) (lf 9002947957855609290808) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9298167919530025418806) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 7674584199774221926408) (lf 16175194321) (lf 16175194321))) (node (node (lf 31337759301641) (lf 11543273516) (lf 1153049061244076102) (lf 31337759301641)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 48933972287513) (lf 698134917183275016) (lf 48933972287513) (lf 48933972287513)) (node (lf 7047159865) (lf 7231790286609372577804) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 9003056021156922195982) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 14362894422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 123156845821996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1130537657895387172) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3342703) (lf 882795692824231972) (lf 112710479093899)) (node (lf 11142328842320922066958) (lf 100065759117336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 7527172400960118521908) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 1130538761970434152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 1153052358839484472) (lf 117110136348821)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 8855392024062220468288) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 8707691939896383438856) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 9076843033735778336848) (lf 828746454143238280)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 85221278679048) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 7674674273965792755724) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 1368229) (lf 1080981565829988419) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1062950677531951160) (lf 15906709733) (lf 15906709733))) (node (node (lf 86871016292486) (lf 3391869) (lf 9076861023945032040484) (lf 86871016292486)) (node (lf 1581229) (lf 131951596797976) (lf 1581229) (lf 1581229)) (node (lf 114912724033677) (lf 8265096207105371308084) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 6789032397843495747592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84022336846697872777953286) (lf 774706001822973982) (lf 9002947964452679057476) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 7896125283639350624284) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 8265105225299742343240) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 8560181037701221892104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 103914386137229) (lf 12214362166) (lf 140753326932056) (lf 103914386137229)) (node (lf 4362592287) (lf 8855355976573503766558) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 1157563658807279808) (lf 1062926485121859596) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 7674584207470803320854) (lf 11208351879)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140754334285892) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 878288798956634136) (lf 1153051258119880742) (lf 1204243)) (node (lf 29140480991253) (lf 86871887822876) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 7822320307239519846454) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 1152999579059339272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532423) (lf 13087522846) (lf 1153056757691367492) (lf 118208171532423)) (node (lf 499763) (lf 6715389548831227346974) (lf 499763) (lf 499763)) (node (lf 999917328870719638) (lf 117661971955796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 1098953083654438920) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 1153056760375722092) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 95669054717996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353181) (lf 1062934733740933134) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 747675609374965774) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9076689875064563744782) (lf 1204359)) (node (lf 794689) (lf 13691805772) (lf 794689) (lf 794689)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589668560) (lf 1130504672546062372) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11476770955) (lf 3473761) (lf 1107967979624792086) (lf 11476770955)) (node (lf 12684992677) (lf 6715398552731947221016) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249747592) (lf 7379517383576880857140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145189) (lf 127553751547992) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235091) (lf 878288799225069596) (lf 1071957873766629432) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 9297942725255005323292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 112163071557696) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 7231871349203642138632) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5972893717) (lf 1080958479508570156) (lf 1153052359779008582) (lf 5972893717)) (node (lf 1400987) (lf 7379508364282998194206) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 698140414741495816) (lf 778333) (lf 778333)) (node (lf 1693417238545760312) (lf 9076464693983683182604) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 1153051256509267982) (lf 2483200005)) (node (lf 15369412773) (lf 16107462768) (lf 15369412773) (lf 15369412773)) (node (lf 12027664485213765386246) (lf 8265096202707324796972) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3482023) (lf 891802892078989348) (lf 112711552966797)) (node (lf 11745419407) (lf 7822284261949826400280) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 9298059832039456702516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7674737355146901635140) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 7527136358968959959068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319253) (lf 9298239982621621616704) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329415253) (lf 1153022668803866632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101165338640520) (lf 12080144436) (lf 9076870055333542608976) (lf 101165338640520)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1062934733338279944) (lf 2056415) (lf 2056415)) (node (lf 210014640652382) (lf 7674728317161321299980) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 8560181044298291658772) (lf 2617319431)) (node (lf 1908903) (lf 1135039055815114819) (lf 1908903) (lf 1908903)) (node (lf 40136939708425) (lf 9297978763947629002798) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130538758749208632) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3506557) (lf 828753596807315494) (lf 783713206178758790)) (node (lf 131954281660588) (lf 8265105198911463276568) (lf 131954281660588) (lf 131954281660588)) (node (lf 121509793800333) (lf 8855446060660679245876) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 8707493781512778776584) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 1062957271447437380) (lf 100615582834835)) (node (lf 106115288719541) (lf 116558702215196) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 116561923440716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 9076689871766028861448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873428) (lf 1080963973643788342) (lf 140753863868504) (lf 990895282651873428)) (node (lf 516151) (lf 123155906297886) (lf 516151) (lf 516151)) (node (lf 8389369933) (lf 137998105247756) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9076842996352382992396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 828744800714293270) (lf 13356032135)) (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 9298077843139431333934) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 882806687940509752) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8855148809891132719132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 9298059833138968330294) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 8707529810309797806088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 963857187447791646) (lf 9002947965552190685254) (lf 7895918115861830975622)) (node (lf 516139) (lf 94568603549726) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 1153049057083326472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509813789) (lf 1135012667535679552) (lf 6509813789) (lf 6509813789)) (node (lf 12953559225) (lf 7379508371979579588652) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 1130494775867523092) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 828740402667782158) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 9002947934765865107470) (lf 1335435)) (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 9298059827641410191404) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1130512369127571492) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3195235) (lf 9076861016248450646038) (lf 13624500363)) (node (lf 15906218125) (lf 8264925054926368129048) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 138004682096728) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 9003056044246666379320) (lf 86321931657349)) (node (lf 31339772698647) (lf 7822230220953321111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9298077853035035983936) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 9002758780282980319240) (lf 17248952553) (lf 17248952553))) (node (node (lf 3825410057) (lf 1135014320024813612) (lf 1062963868517204048) (lf 3825410057)) (node (lf 1548349) (lf 8264952079822667284510) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 828747552714588168) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 9076473701182937939980) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 9076897040647423164430) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 16912449603) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 1062940781927301158) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707914) (lf 3408249) (lf 8560226089090658467876) (lf 918828892453707914)) (node (lf 131403384938639) (lf 8265042148516679974936) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 8855355988668131672116) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 140754334613612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 8781541999571487998020) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 116561655005256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 8560172030501967134728) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 963869282075697204) (lf 1153056758496673872) (lf 253979)) (node (lf 12685058205) (lf 8265006123018195828766) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130537656016338952) (lf 1728667) (lf 1728667)) (node (lf 1720439936224313406) (lf 891789697939456012) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1044916484390453268) (lf 2617434119)) (node (lf 1908901) (lf 7084252369413516525592) (lf 1908901) (lf 1908901)) (node (lf 57730333745223) (lf 7822284274044454305838) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130517868833275972) (lf 16443547813) (lf 16443547813))) (node (node (lf 122889) (lf 3408255) (lf 891803991590617126) (lf 122889)) (node (lf 12148170899) (lf 9298239960631389061144) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 6124958618387998687240) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 140750642413636) (lf 118208171548823)) (node (lf 106115288719513) (lf 138548935098396) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 138552156323916) (lf 135804116164807) (lf 135804116164807)) (node (lf 974963) (lf 8707800026287440527368) (lf 974963) (lf 974963))) (node (node (lf 2080563215) (lf 12886237248) (lf 1153051262549065832) (lf 2080563215)) (node (lf 12953575607) (lf 8265096195010743402526) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1130538755796418572) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 9076870017950147264524) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143286557491204) (lf 3424599) (lf 1153029266813255702) (lf 9740205143286557491204)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 131953073193006) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 918823944382414872) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 8265060179407863906358) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 7674521149379438624776) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551422750854) (lf 1080971123556745246) (lf 1062958370959065158) (lf 7896026205551422750854)) (node (lf 1564861) (lf 8855211861385427648542) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 138553498501216) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913369) (lf 1153052355618258952) (lf 7986913369) (lf 7986913369))) (node (node (lf 532511) (lf 13422362691) (lf 532511) (lf 532511)) (node (lf 1153027620231151800) (lf 8855247897879028072492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 1130531059751780372) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 1153022669206519822) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8781532962685419290638) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 1080973872671359048) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1130504671606538262) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3440987) (lf 936831191771381782) (lf 110511187370117)) (node (lf 11068532865973856059428) (lf 6715389545532692463640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 9298113871936450363438) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 114359611883600) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 963853888912908312) (lf 8560226100085774745656) (lf 46732801187861)) (node (lf 103915996881045) (lf 8855211860285916020764) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 8265096208204882935862) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074449) (lf 1153003977105915912) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910025) (lf 864785690951942188) (lf 8707908146763358076998) (lf 1677910025)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 8855446079352376918102) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852597337) (lf 639588118806249484) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1098956382189322254) (lf 1089541)) (node (lf 55528894341157) (lf 14227767363) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 9298077842039919706156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887))) (node (node (lf 5167751181) (lf 3342697) (lf 7674674287159932289060) (lf 5167751181)) (node (lf 61026049777679) (lf 8264952076524132401176) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 8265006135112823734324) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1130533264412213352) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 864776894858919964) (lf 1153051259327840312) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 7379517370382741323804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 138551351017536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 13087653934) (lf 8707908152260916215888) (lf 101715094462613)) (node (lf 4094074925) (lf 100066161770526) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 14020088509751603462204) (lf 747674509863337996) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 828743701202665492) (lf 13221601413)) (node (lf 15503646887) (lf 1080980466318344259) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 8264952088618760306734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3187075) (lf 1153035864822644772) (lf 96217938911371)) (node (lf 1581231) (lf 116558433779736) (lf 1581231) (lf 1581231)) (node (lf 130305886871693) (lf 131953475846196) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 140754334679156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371475) (lf 1134992876326379548) (lf 8560226106682844512324) (lf 47830836371475)) (node (lf 35737953558553) (lf 9298059818845317169180) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 8265096218100487585864) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 1153029265873731592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 900819991971561526) (lf 140753058463832) (lf 1286173)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 140754333794312) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569248) (lf 8707800028486463782924) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 9076861015148939018260) (lf 11208302727)) (node (lf 15637880969) (lf 8264843990133075312664) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 7896107279136445759534) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1062957274601717828) (lf 7047274567) (lf 7047274567))) (node (node (lf 663565) (lf 702645109250031640) (lf 8781587019075087368230) (lf 663565)) (node (lf 1482805) (lf 7084261378811794538524) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 8855301946572114755638) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 8781289765007005958152) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 918841536971112478) (lf 9076861041537218084932) (lf 118208171532435)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068439) (lf 8855401037858544992332) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 1044909887320686600) (lf 7986667575) (lf 7986667575))) (node (node (lf 999886538786652302) (lf 954870336271843392) (lf 1153052362329145452) (lf 999886538786652302)) (node (lf 12819226783) (lf 8855446048566051340318) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 85221681332238) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 7674584203072756809742) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 7674737325460087685134) (lf 1335429)) (node (lf 532505) (lf 1135017065582231619) (lf 532505) (lf 532505)) (node (lf 1613893) (lf 8855301941074556616748) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 1130538756467507222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1138699) (lf 3375457) (lf 1153035863883120662) (lf 1138699)) (node (lf 11611234469) (lf 8264916047727113371672) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249747652) (lf 9298167915131978907694) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040712) (lf 1062963871671484496) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840616371656237060) (lf 1134990677303123992) (lf 9076734934150581715000) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 109964048269376) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 738665111585325064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346057) (lf 13087637548) (lf 9076861042636729712710) (lf 48929945346057)) (node (lf 1466539) (lf 9297942726354516951070) (lf 1466539) (lf 1466539)) (node (lf 5973385241) (lf 698136016694919176) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862825560) (lf 666609716570521612) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 9076842997451894620174) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 15033720928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130538757407031332) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3375473) (lf 8560172045895129923620) (lf 112711552835723)) (node (lf 11142328850567594852366) (lf 7822239225953552613400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7822320306140008218676) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 140754334580840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 918820090991370268) (lf 9076897063737167347768) (lf 117110136283269)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 9298113881832055013440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 8781478916191355863048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122707067016) (lf 864790095440904244) (lf 1153049061915164752) (lf 84122707067016)) (node (lf 8389107757) (lf 8855256897381701435422) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 137997836812296) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 828739303156154380) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3178821) (lf 882786896731209748) (lf 1105927)) (node (lf 11208532105) (lf 1135024762163740739) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 7822239238048180518958) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1130533261190987832) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3416479) (lf 1153051257985663012) (lf 95667109314694)) (node (lf 1974445) (lf 138548666662936) (lf 1974445) (lf 1974445)) (node (lf 130306960662733) (lf 8855392017465150701620) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167116) (lf 7305541231908302716936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517438318590189256710) (lf 878296495940796446) (lf 9076734940747651481668) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 8265060165114212745244) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 8855446071655795523656) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 8707754990291166740488) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572181645) (lf 954863182198366262) (lf 1108016358136594520) (lf 121506572181645)) (node (lf 532543) (lf 9298077834343338311710) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 1130504670935449612) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 1071933684510818316) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1153011674626949142) (lf 13355835527)) (node (lf 3154468875) (lf 6420178589958019465240) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 112161863598126) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130517868967493702) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 1153056755678101542) (lf 1543675923)) (node (lf 31339638464533) (lf 7822131141761518780444) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 7896107283534492270646) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 5534689829625983565832) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 954852741804097566) (lf 936857580050448454) (lf 118209782210711)) (node (lf 499755) (lf 7084324430306089467934) (lf 499755) (lf 499755)) (node (lf 1108007568553951382) (lf 123159530176596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805928259798) (lf 1107960283043397640) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080612377) (lf 1008911876090257472) (lf 1153056760509939822) (lf 2080612377)) (node (lf 12953575609) (lf 7822203208151649861676) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1071941932995690510) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1153012773601722382) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 936826793724870670) (lf 1335431)) (node (lf 303139) (lf 954875276826345539) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7822320301741961707564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589652176) (lf 882795697320525860) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624254603) (lf 3490145) (lf 140747555405846) (lf 13624254603)) (node (lf 11611185293) (lf 7084333434206809341976) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249731208) (lf 100067638165556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241481) (lf 138004279394392) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 1098979471933505592) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 17248952557) (lf 7305658325498614562824) (lf 17248952557) (lf 17248952557))) (node (node (lf 31337759285257) (lf 1080958476085649452) (lf 1153055658313941062) (lf 31337759285257)) (node (lf 2056363) (lf 7527082316872943042590) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 7305586270103599759372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 9003083042754686468110) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 16107044931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 9298113870836938735660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 3539313) (lf 8560181053094384680996) (lf 774704907278172292)) (node (lf 12819226767) (lf 8265006119719660945432) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 1108015258624950299) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 891820484265033796) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 105563585773596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 112163608428616) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 7305793433487435923464) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338624136) (lf 13087703092) (lf 1153052360450097232) (lf 101165338624136)) (node (lf 12953559197) (lf 105563719991326) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 1130533257969762312) (lf 1826971) (lf 1826971)) (node (lf 210014640652350) (lf 882782498684698636) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 936830092259754004) (lf 4764803079)) (node (lf 15637733513) (lf 1135039060579942512) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 7379562416274619760686) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 140754334187576) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739465) (lf 3539325) (lf 7305793449980110340134) (lf 1006739465)) (node (lf 1466419) (lf 8855401009271242670104) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 8781280757807751200776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 810734798842003486) (lf 1071964470836396100) (lf 118207768879251)) (node (lf 12416639157) (lf 117658213859356) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 117661435084876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 1153030365385375752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282651873420) (lf 900825483422752832) (lf 140753998102616) (lf 990895282651873420)) (node (lf 4228243487) (lf 131951999451166) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1130531059214909452) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 9003074034455920082956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3490133) (lf 8781478923887937257494) (lf 1122313)) (node (lf 11745452171) (lf 7526983234382605828120) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 116559910174766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 864774695835664408) (lf 8560172056890246201400) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 112162400469046) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662171752) (lf 9002677715489687502856) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026205551489900690) (lf 1008895937332641822) (lf 9076734941847163109446) (lf 7896026205551489900690)) (node (lf 516123) (lf 7822194193255813709854) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 131955757547606) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805122822326) (lf 9076861008551869251592) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 253977) (lf 918844280247222339) (lf 253977) (lf 253977)) (node (lf 141300197728441) (lf 7527082324569524437036) (lf 141300197728441) (lf 141300197728441)) (node (lf 778327) (lf 1130504671472320532) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 8560117990604973473806) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3440941) (lf 9076734911060837531662) (lf 1597579)) (node (lf 1368227) (lf 1080976068271767619) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 112161729380396) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 936838892849070116) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9076870023447705403414) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9297978767246163886132) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 138005084799064) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 783712101566103580) (lf 9076843020541638803512) (lf 99516339658901)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 116561118134336) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175145169) (lf 9076545756577952743432) (lf 16175145169) (lf 16175145169))) (node (node (lf 5972893705) (lf 819750800632234030) (lf 1071971067906162768) (lf 5972893705)) (node (lf 4362575925) (lf 8855247890182446678046) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1130504670667014152) (lf 778315) (lf 778315)) (node (lf 1711436585663037532) (lf 1153003977374351372) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 1153055654555844622) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 16913031292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 3424633) (lf 8707800041680603316260) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 9298059816646293913624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 9298077846437966217268) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 1130538762373087342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830433718291) (lf 1080953531236483100) (lf 9002902928456405270596) (lf 47830433718291)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 117661166649416) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 8707745983091911983112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 1008905279020490804) (lf 1062977062656868440) (lf 1286299)) (node (lf 16980091061) (lf 8855301933377975222302) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1107970729612066824) (lf 2056395) (lf 2056395)) (node (lf 141304224686305) (lf 8560181039900245147660) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764917767) (lf 3424585) (lf 1062930883168370708) (lf 4764917767)) (node (lf 12416491657) (lf 7526974227183351070744) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 8265006131814288850990) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 107762542116932) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435940873) (lf 3441023) (lf 8560181054193896308774) (lf 5435940873)) (node (lf 16308936883) (lf 6346391615862070296604) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 105565330604086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 6789041405042750504968) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615582834823) (lf 878307491057238046) (lf 8707908145663846449220) (lf 100615582834823)) (node (lf 12416639129) (lf 7896161312436369653788) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 7896161338824648720460) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 8781587002582412951560) (lf 7986896983) (lf 7986896983))) (node (node (lf 4228112399) (lf 12885450816) (lf 9076897090125446414440) (lf 4228112399)) (node (lf 12953575599) (lf 8855392005370522796062) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130493675953225742) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 1153055654421626892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10268778631) (lf 3490135) (lf 7674737329858134196246) (lf 10268778631)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 138550143057966) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 918817891968114712) (lf 891813887195267128) (lf 1220629)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 116560447045686) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 675614716802023432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1071965570348023878) (lf 1253401)) (node (lf 1548467) (lf 9297933719155262193694) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 138554572243056) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 9076897037348888281096) (lf 7986913337) (lf 7986913337))) (node (node (lf 794655) (lf 13423370312) (lf 794655) (lf 794655)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1062934734143586324) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 7305793436785970806798) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p34878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2394420c37b109a210299fc32711be20ce4608832a67b101c32d842d0bce14ec8fa533ba676299c0f88a7ea67707dc1018af2a673186c3724a73a6724cec10a81ff14e54cee99c8a7f03fa2ada99cc1f70422083c5de53378ee21dbc198856ca66b0cb42b641d7837e075a999c3df0dc94b8e97182150422082c52e53318bfe183a997d32f041e07f41048a58a65f4cbc52e81f114e54cbe0fb820315cd4cb604980b8a65707140df80b8a653024c0665327844209cc0125325863e0902991c2a30dcd4c8600b8636a63f19cc98ec401086d44be89787890f0e4462897d12f0f1a474a98dc0e91f914c6633f86e2a62f10040308438a62b0b6c1cd53138efe1df488853118dd21f92403c807261f23243f3530d8dd22282985c855118e1f9246cc8d911b621ba984c52511a221ce4608872a60f18dc3cc87290b854c161e583ec917f23443c987dd8fba22fa981c5cb0f3d104e1ff84129f1b00c401c8f8ca603201497fc8c710a94bf610b822aa5f7019404652f98cea1a6a979c79925e54bd638086550f524bd436852f787fe18fc2328412a5eb1f2416180d2a5e71c942e152f185de190401a822ca5df1d2c3d752ed81e204ca975c1e907ce034a05fc15d0c0207b205ec0bd001602fa912c3e524494ba62f1841909b51d063a387410c6d16663b187b489770ebc35a87a483d307040f444b5896a166425d52078baa1abc9034801a5022002973ca6903ee2bd2972c211041607fc52c52e3a5c6299c1048ab6a5c7080c1078b3a8f6317a43d8413b8f2e1ebc3d887230caa18da09ac135001a04ea970c04b084d1f5e3f387d5800e1f5c3ea52df8d4a128296ec097098202ea225c07308954b6e8fe888e889710242b4868108954b663288424a5af190411552d58e42142229bc70d01a514c629885370b854b4e171839aa5a31024240867908914b3e16d8334a59b012c09b51ada35a44148838781221d46b6966919b0f0a46b2966c78d0f06468a965c27d05a94ac60df92b0a59303c40bc52c7a58e40bc814878d1ff54b1e96390230f063fd2963c7850f023fda41bc8ab106d4b16203821d009a0092961c5110b854b0632b84d308594afe26587190a094af632f804d0851214e4468852a577232440352b98e461dd295bc481256b19e495752b381e60e6a04fc1c5013d4ac62e1838503b111162048444a55f102422352a988124aa2956c3b9168d4aae34f86e2a5531a1422352a7843e092a952c0f702e54a8e0788172a54313ec30751f98bc247e294fc3c103a94a76095811900494a6e08a812500494a66316875083ab179c0ea52978bc614fa94ac68125271024225529188121a14225527f837e49fa3f7c8b90fdd49f60df927c8fef22ac3fb48a9917222a2947c5df0bc22d4a946c7230e9d4a2e3cb87b0a5132324428487991b621e2943c8cf10394a169018890a50721e446d88ca90ff226443f52818fba21f2939c1bf24e549fe2f5927d876e075a93dc853111a203293cc5e909c147ee2f591faa4eb05740da52738bda49d2908c8511192228a5d9c1c1038a0332574c4ff09f618242728bb315d2350c2ee92790f8649e463286df07b235149399211059a3052908c26d0d62484293cc7c91a1e495c0e08d0f03d207ac03580cf012649d493bc209168549d61e281d6a4e70304061920b178549c639c83ab0f4549be34f86d0a4db48f437c526b8f720bdc46c88db105149a633b869aa4cf193c3a886270d35499630d8770a4c7189c31686e2a4c3186c30e86e2a4bf19f43b84ae9858e2ba23edc8cd0d621f6c45886fca47b236446d88ae91670eb435888d30df21f7e3ef88b2875b0eb491e525d83e22f0a92dd1fd1195496646e9203249f0ea49274ae9976613fc27d86090bba1f2457482091a1d2ba66879259037e0704574525996861e5c92283c503ae47d492a9253098202b42e180f5004a492c92bc1fd1785495605981d6a4a70884111839aa4a312742e1524f8bb21ce43d1524da46a0fb2925c0c903d5492607c81e8a48f211c415c8cf10554916205840d0b85490e2bd850f0a5149062878556a40b481437e523f8d620a2a91ec5d924771ac43d2523985b609c41dd839a95d307f45745237869a1ce41f687a1246b480c4235233877a48c608f91f48fc71f8c43c8556a45f075c0e983bd026d48b616c8326a4570d7c0da52298bb21e8a913c127036d48960e0815b03d1488e327869a901f196c21546eb900a1ba6463880e81a71ba431286ea81a3034400980d2976713ec1f98bb3242707f46874bb389f62ecc1f28bc2976713ec27f8bb31a85301e472884b87da1f863f0884a976713ec67584fb07e62ecc60383e71785301e1e38d0f06920fb442287e311b20f1c632889b8dbe1d943db47d38fa6226c30c4bb38bba13ec27f8bb316860e8c6874bb386fa47ec60383a117660f9c16a4c07a3f6301c107839f242548861af921f80fe48760af81b4a4371eec90cc2af11c2209e45a8826a42f1b7c90ac5fb0f75484e8fd91f51512047c5fa52118df2483e15788af1047236c411520d81e20092905c1c103d548262888540a40f1be43d292059162480e46788cca403018c06651ff91c6200e44c8802a3fb236c46c51fb837e02d48fcc3c103ad47de316861d078a17b48fa81d50f66047c3aa41d5837e04840ea51f5837e07528f9c08b036d) (ReplayFast.packedGroup 6 0x10da125c071043e0cc412553fd8caa4f5a3f4d3fd03c5054602994010fd20542a00c02b033201f29ffc54d08714ff63c690a690fb169443e88c1110d4fee04b85c2a7f301bc94953e98e46196c9f453f78d061dba9fac6a10b854fce0c8807ca7971ea43675357a6ae1fb29ded30f00f90546077818502a142f62b193f49157206430c8843113d078e9de81e290731024039856908911c262f18540888f102422341e3915642f433c81e3089a1024384844780d2111a384cf0d0e12078c85e8651215611ac85d4709a14e3c3445593cb00e641b441c90a5063a01bc7f38055043242f433c81e3089a1a6c37787090e26430485f866d054e1a743708240a79722ac0f1844d256a42f29dec263217922b600d80d4915742cc0f190bd2176117c1328f0c8dc31b8440c8843115920e612a90bc8ff7236c41c837a8fd31fec45587e883c7078c9e580691e1a01bc9de53e18cf24f829e5d0bd03c6098c13290a72166013c85d8255214a4f2c836806b277a3c329e5c54d080219cc9e593e7863a4f329edc03d01194f4e39187708a8f102433c8485088d150e2a185a90a8d4c96030932483c7078c7868265217910ae203842aa797135421c53c58bce074a3fcc8c70ff1078e0f190bca7530c741204e1f880e011c70f430185660e6a17cc30105f20e6a992c66f09aa1ade10c9324886b1a7435b41e383c601549e541e383c642cc9d48435218a09548528671043242ec0cf93db00f94ea633c8409005e4f4a7d0c6290c560092710c2a3019d1dd6200832327524f3426ad3c510b510d612a90a504c6429c0f190b309aa1dd20f1c263214e0954852805527ce388400081e3086a42ea710c05527e5387e26b842889ab102433b8e211c3e009c0178fa12156194423e8449085215742b184c589aa13142e14775a17601540d1877500f94f8632893e0a7eb15742e14435a0da068c02a831d0a9a05443fd88ab08694fce0ce807ca7e319ac98e53ef82c606d29f6c0570cdd4f6e3f5888d102e090418f93daa7d71c9c1cd489d9192227430c53e98a760c143aa53e78fda210c42e931ea7cb086402a93258ce24c929f1c69f0da54f8623e869aa7bf0ffc0178414a593069c96453dd8dfe4aaa9edc263214d4f669da86cea7af1c8c3d4874ea7ab15942e147758fce232442887eb111a205c02a8785218e43149ea8319063a1dd42b4906ca7ab0864120823b0cda0a8c860870501a51dd633c840908921dd423e872321564f4486153d3a15611f4223530fa61e21429e8c02f10b14f3e391876ea79b08643398240a797095485253c988024f0421c53c790b64f1411f466f880219bc2a58438a78315243b9429b8cd2063c03e87ed0fd6210c44688a7102e1a3c37786f127824302148c29b05220e6a9cdd28910ad053610c8189063a05349cd8240a78b223440b53c38b6613629e0c21904824eb411f8319218a0a8c33e925f277f18b437253bd81ba3f9a9ddc62d0dd94ee697f88a083c700ac82280f1005e42ac2038fa1004e388470f80dd1fce024c0128223044207341cd81e3056e4d320e6c29b039a4de29dbc6d1276b18b43a7485987fe191c28f8414886b100442c84348ae70b9c3aa45718ae216c42b952a980ea4aa29d9c5110add4ec62908414901f101c40753af80a60544000807ca75b0c8c45c53ab8f1a1e1c853830521853e8601680291f414ea6337855108714e9e03e833b911a1faa19cc339070e0cea9d2c03b26954bc610b92f0a73b1d3c16f8752917308649ce47f191721fc29d1c00d001205ca9d0c00902e94e7e10c823f262201f29cec66900ba0902221c40908854e6e40a939991561fea18bc06f088d0c4e18b837f06254e5e2ed93958bfa183a9c9c15d0c0215ba9c8c1210bce15029c7c4fb0eb12fce24386510d3505ee0bd8cab075e2fca0bdc3a5073e0e845ff417782f600540bb522f81e204c23acc5db0c1d1d4e3ac861f0ea51b6600d80ad245d1b5636c861d0da94e3627d85dd09c54e2e2ea80a709761ad4145938991a6208645a8820a70f1ce439e8d2ea70b1f2430a538384da0aba9c0c65f046d4dfe29985c2a6f74dec9bec20304222d62466c26d0dbe0abc46688cf10494dee530820b15954de604980b6a6ef1c8c3a853758e460e0e32d875083d70e0c1be85ff03d54dce2ef87c8a6e3101c32f8237022e04b401280ad085923d69b888f503fa23a29b8c1f7041e256a9b7c3e3066540b631a80249fef40b47fb536d81e205d27fbcff51fee1e1c7fc502da05a1e343c49026a05b408c3c5902ca6d7195c26b86d8a20f441c88586f122114da6200868f1142231c42a8436a6cf4d4c9b2c21526c708445595361a6c207dc1088b8ca6c32a740ff8a6ea6bf08449aec1ff14f14d669ac8acaa6b713e42788d58a6b307dc5ea53579086229a9a3c2ff026120769a3881ca21b44348d5919b0f16441a115c21700620a0c115510da21a46843c49104a21b1e343c3910ca6ab03c409b53539a464d461078acaa69f024c067534d8126032a9a5c09301751dde3cb87ca8ee71dcc3138776a6932a3c0fb8b7aa68f233c46e5249838249242e14ad9a68e2b640ff8a80a68f07dc1088be684971a0c12552e7a5ce080c53481f115014d160fb8bb6a68713c4903533b819e09cc04982a0a5cb101c2ed85dd0859185e972933a8c2b185c2d38614a683)) (q (ReplayFast.packedGroup 6 0x12c98f489f808e227aa29c86b1109512e178944aa8a301cc95a5421a8363ddca10944f81c63f62a26c64b082550ee33c943aa89719241165449833e01f2a23c2db066d5116a0d8f7700aa510e12a90eaa883067c8e5542184c64494a1f91e504aa43ac336941b1eee015412e90cd04c64494a10823f28660a8c153909d288240caa10d41b1eee00b440b833b00fa1134a109443231d5086a0d8f77284211540239166a887506c7bb8679062e0374819544180d64d3aa1fd41b033a3ddaa1ec2a3257950ee2408316a843506c7bb844d08b61154a105439a836061c7bb54378e0a47b2a1ac03705de08b2a19c05d063a0902a18c8730b4950be2d3856ea85b186c957542b824e4822a14c15701f94bbe97791caa84f4aec451868ea84b16c430754238a42500a9eac55f27a950868d891670ca2227a382c6750e091c2e38591eca837506c8e5541fa5760d14116541da57608b2a0dc26504c24f148ed454780d2151aa0cc11f077a505e2f591f4a82b1e348e5541385724d3a9e2c78d22494bbe3c391e8906319a411f42ed8fce1f9495d86e9045a4bf411f8241074e0bb413683d10fb220c419344e380aa500226ec4dd0b56138a710c6e91c42430c00d93c49c4319cc03086e91c4208fa908d21125dd4ffe02f93fe85270e6c14986a38d464fa2a08c8211075503e16d830ca8171d8c56453f18a7610b29f6c6250d9d4fa604a827a95af16442bf8ad6a7cf17ac9db50bba5fe42ea9ebc5df0f594ea602e93a8a79b176c29f4437a63a1bd421b53c78bba13629e2c31902f14bbe01992eea783191ca0153b98082194421453b7876e47d29d8c3e103c94eae18e92f68e0b1c1434d539f8cee4f3a9cdc5eb03a54e2e9cd8438a70314fc2dc84daa6ff16cc307537183a617ac21353478852109c32d8540a66f17fc0f3531f8a76203a989c06908894ae603492b8a61b127404f4e1b9c3638742e15211a4224be631f868ea5ef42ec97ac4d521854bbe25592f6a57b4af485d52e18cae10a296fd26125f1498e93187f4a5b30f9496bc5ff24154b062f081d2a57b217440c823e88931a1422452b98cf21122947d245281549563419336829b19a40a6524b80aa4e7a91fc21d26e147de33e937e9c3f19ac9e348db875e4e2a467c69f25e923063cd91f6916b0ebc91f489f880e387a3bac0610ee9226603093e6912f03cc9a3488d8ef64c4a445c21725ad22263cb92ee8b3317dc2cc48878bd64952117c217045d08a610b8228845b085c11641cb8376072a20bc3ff082d07860de81e08477086411d4439880210e211fc219047d08f610c823c909b0f9c925443b880210ea41ac84d106920fe44c883e90ef226444b486d913221da431c89910d9210e44c88628fdb210c3f64007911a001a42dc88d10b521ae45a886a90c322d443047f3916a1fca42fc8c110bd20b6460882c907b233c41e47d9919e1f62433c8cf10cd220e46d8882905f236c4174619913e18622d2c8870b49221644485a49107220c2d2483f9116169241ec8850b490dee41f837a907720f41bd47d990760dea003c7d9000d48e63d48655276d48a631686d0a3f306fc9e250c780b64fc2862c5e12661430e03093cca183117c9f6431788120c5a85fc21d270108ae322822aa177018498f4f8d806a3e3205fc1c1017d42ce20592de8f631e5c3d850ab880e4b82853c4072581429620392d8a0db06fc8fc50458bba4a3a07ec1c301f91cbe3cc872e84f7088413d44a1881612820e8c1bf03a1074e0df81d283b306fc0ec4237843a08da213c407084d10b6203842c8d531e6c35447af8f2e1eba3d6c7970f591126204844885cb088c172451b881a146a0f3c1c103cd07b60e081ec83cb07040f247b38f2e1eca7f3c3b1245110a62038428884b101c21248398d0220e2786c4072579387e266842891930e3c1c48334918f14442b548a782a600923f5c4690fd521c634092ae90ab19fc95748518cae387a0f1c3e3247103be0f190bb0f1a03bc8534819908620623fac67d0edd1fa618c93c08db34c3434740ef84c203ba21bd3b90d1d10562dc8574853717ac36c40ef9e1a078c077847521750546448810d919e21c2077cf0d021a429402a810d214a10543f4843721763c342a481e30f021e1c86290c3218e15a4391906d01de41149d593e9215618fc017829b217e19543d48750821b09443f440ef831e1c8c0f1802b2802054407787e70fda0c64464884324be21443fa88a7218219943f590ab021a42fc31d86f10d1d043632d93d70f5214749ba82e702191fae1ff863f276110563f484370a9242ec78681e32166100433380570872215c42a88c9118e21443f287872186500482281e30f0243149f490ab0c7e00bc03e858f082910de3f490bb1e1a078c3c08787218a430c391940d214a19a402a87eb20da0cb495c925f0d02430485993c708023f9c03592c9208a10dca0047eb83c61e048628787218650348528055031e1faca00807d208a00bc9f490aa8fd7078ca0690a50cd21fb43f58843111a217440b88b906324ae434090b327ff10049ff540d8d060cac95c47e98fd242eaa05d2f30b8603e428d536b853a4daaa04c0752521501e07a85c2a6ff4efc3b745398a724dfaa02c219054e08faa01c3ff0829090610c8240a753086433493a8a78f08649f882a7278d10de3f6884310ba) (q (ReplayFast.packedGroup 6 0x484aa65c50f0af61d8c29488d90f7153261ed949ea8ef0f0ca3b54c784620c32a62c6df0f75530e2d984dea983195c21554bf907e2352a5ec245066552ee1d2924d0f4552e62ef8b46a96f232c8fe94b58bf64ae28c7c5d10f26463c3d154b38bc248c2a58d125096152be2f0906d23ea010c0558111004952b616c949b8756526aa3bc5df28ed52ae32d8428a95317848fa54a787a617ec3c8c7650f7250e43c854a58e42183aa51c51501f951de3df9476a9434934a36549f8ec61ee2a4ec8cb24e1526e17b882d293323443d1549786ce01fc0da5495a40a1e7aa49d2730bda0a749455491823e0c42a47c231061d5236288856ca9170b443e354898e7a1e4aa43c0ff23e952169bf84dea907049c18854818dbe49b2a3fc6df18c951f630f8f16a8f7141430a54798e6e1ce465754778d8e4a2aa3ac8d510ee181aa39c76528e350fc95c546fa5721cdc46e9203260551b62e89270a8d701cc951526da4da1eeaa34c867096d519e2ff9224a78b1da416c93c4a8cb1a042215463a5e61d52a30c8dd240649c2a2fc6a7094151762e887370f45514e39b8fe6a89f04b48fa54458d6a2da2a21d25b0f4530be6bf86b5185d50fe3c994398fba237aa1bd25b2571506e41f88e2a82721cc29253c5a6821ef29dec5e1276d4c2e3b487b8a5730f543b287b8a41b16c429e51e98bfa18428edd4530961472e2ed8610a31f1f74468487f90fe238a8b3c681088d449643188d4a1d723443ee8794a19b408c0ee9090a13b12842e150718a8214f4819c04b25c13f660e4904e9eef19543a88f178c5a1b3a77dcfb11f9a1e2c7eb4eb78bc249f2456c5e103ad1c2e03984448e0f0f741ae83fc80bf1c1c385806100be3be2385c7071e2e017477d470780a6015402b90708ae7015422f867300fa4c2c21c431b834a4db215ec485257109fe01c944b24f621620e7c5a90a6a4a3a0e6c043027206fc0e785c281db03b481981cd057a4ef48c7827f0ce6510a13fc27f213a03b481982bd277a463c0e6825504c61c1c87591250fca1ba444c427f8e1643342b980ed20660af49de918f115a073406086db1d6e01ac38387e70fca4aec37492fd045a0e9c12a8263282643ac8928fd9218608fc174827f06365172383c7070ae6073413191db22491c2e38582bd01da073433a86390d351c1e0769033057a4ef48c781cd0cea506c3838f76a19b433407682bd039a194ca1b46e780d6483215ed1cb089a22b415e94630ae70734a0d8f77005a513a15ec1cd0ae611f48c787e50dd21b9c456903301da0a8c15e90eb1d7719cc11f46e7839a1a6475d452d910621bc2964573839a1a6434b844d01da19d4819941b1eee459c01782b904c6097489290cd0c961b9c31691db0fce4a2495d9403289608b428e857323d1476e456941b1eee50fc03e48ada88a0732180c0f305c907368ed91cb278a0c040e64831846e02d409a47ed80d622b40be4301a3b640cc06080ed0db6506c7bb8eb7005a0c048c7805708c21fb403690eb106250e403e48318c8200b43f387e525761ba4445822d10620e9c1369460a87340cc035943921391fb63f69033282603b2180d03301da01bc180945ea8c7506ca248f76a8c319a402a883104820b641e8945ca8bf504c7ec545d8fb2209415753bd80de2152987c02f03464ef442c47eb8056500498787eaa783148c9e0545b8c5a1d52a2cc2cd046d515e3fd881b05154efe31393bea89f0974866470b8e1603b28d8c2ef045140cea2c903297e70a8c16a414f8cbe053a383c45b08aa46c48b3870717e55106403822ca84318049055415889a1a6a9b4c39b25df1c9c172529190f6154a8f6c047084d15962b29292a3cb197c026842ca0cf00bc03e4ebb81a603b23fcc62d0c3a1d523f6cfd90603506c0718f7681db506c7bb80ed289d073612c90cc829f013421540eda842476ca0d8f7701da11d48e540eda8363ddc076805120660154875804f056a4d3a076c14f2842476c07690cd0c824da48f2866528363ddc03e87e70fca0cec95d86e9114a222c116868f04fa1bbc8f681cd21d60944a0a9124839b4794a1091db0cca20c412082a3068a0b541fd9124829f506ca208f7681db4da4a0d8f77039a419c076903300a2053c03e819704b244920a7c0ed28ae40ca076c1cd20ce011410e93690fda463c204942123b6506c7bb809300de0094076932903b63aec948807d0fca1ba43fc83010a92059c0a7909ca523506c7bb805300aa4274875816725213aeea0d81911eed07363f6918f28b20734819430180de033c94982a30d0a4bba0e6c045081208740378093004a03cc75d8eb92652033c1f381cd06015166a0d80dd1eed515ea0d8f7700a250848ed91e50fca1ba412690eb27e70a9c41853698fda463ca0d8f77005a00bc86691670cbe4da4a2b91b0a47f48fc05b536988f6227a3f6d41b1eee015c8f2942123b619943f68027008e01140219167219a419c31f93f326d1060e0c1807ca7e7506c7bb805728b20cec9f95459a842476c8f686ef0c7e205c40694351116449413e83fb05aa094415192ef906243aa3f6d1e528363ddc02b942123b6199498e94572362506c7bb805710ba1fb4977944100f94bbea1091db28363ddc016802f005643348b390670cbe1334216853b25dd515ea0d80e91eed10de3328436a8ab1944243889ea63f) (ReplayFast.packedGroup 6 0x1a4aaa555fa87a557c6f655638386071410f80750049558601d80b88b5f13942d785c109b250f46f695591bb24cac01d955f81be36d2a1ed55f287954f6a9e92fca87b2ecc0368e3d1cf219cc0308bb300c636d422d81c1287a0342aafd5591bb21394aaf81c5038201bc16080caaabf17040df85af038a02f405b804709b155760df81c5052e02daaadc25d1d495566aac80e51b69553e15a954eaab3036c6f69201838a0704900555788b23a92aaacfa1255d554eaa98bb703de2acaaa9c20503e629e2aa8c63b0d1d553e0e281c100da03523f4c5d907621e9221cc6e925fe430c3f48438aa9b3694aa5c45d1b5955260c7854d0ae5551eaa4954708a611a473855499cb2398c22e8e5eaa8f551c73a55318cae01042449530aa8f114474a55458c82509aaa1c1c3038a101c0208024aa83065c1778aa2aa7f19e434d5299a5321b42a9ec6eb047d1d260248748aa77012c91755098b5e16f46ce8dbb1b8a36fc32a93fd0e461ea4a84853eaa73015c21c5537861604e2a9ac4070812124aa99c6572a610cae1958770a05b070c0e28633205954c62658428aa5f015ca96c1a300f93e860e181c51f41385e0e0837a95cf2b9c02680411b2d2b9e6d0803f1c2d22262f283bf11111b0e10a8ae68d771aec3618636aa57195c32a853c8d4b1e6c35285c2aa53179c04d80930b860e140eb5527a4e6010c60a416d82ce05b401255258a2214fa3a4c30b28f11b06203840b09b11ae636086b90c6d1d0e3a187490c6d548e1f2860102de07a2a90c6270c361d52a8fc497092219e4949551d87ca056c0f255178c0205740f355158c0205740f45513815a0092a86c3e502d60792146c65b263e10ac05981d885130a341b7828895cf082c0ff8ae6aa0f0f843e7550188ce11947ba54eda2a23d1c2399164a993091419c54bf8e7247aaa5cc3c50f5d52ce2f694ec982b17b460a539da73a0c32a44c11f062551fe2f683c50f5e1c5c3d954798cba08da635c5ed18d547e609091f8a86f0ef4a8944bb8b9251d425d52578bf253221bdc37b24ae343a935c243067149765748504a42752fc3d24d53824214fa6a7c1610369212e1cf834d109533ce3dc9439069a5222676c76329bd32ce43d920328a531b62f0923298d7047c60ac3c523e92f0e1e2927309a21ec25a2c7c90c212c9e2ef950c86f7484c5e19501164e0dea5a0c0a103a120a62e5927086f70dec1698c1a86f70dec1698828907709b446d4829905207fc6a7482985a632cc1d981f129662d121bdcb4106f61f142fd83db0f86354c5038a0b074e0d9c0de83f307f20b1c63581f104da2d14a8388db037e07542f08eb719e634e46a491f5110e02b4a368111004a232c0af82450ff60b5c199437b96820e9c0de82d3058e31ac0f880c307ae09b45a283b703aa178475b87071a9247d40508cf301fe17ec16c94570ff60dec41d86ab1052200c4138d4503c20aa46a9831d0e7e0bda5a0c1ff16812d1e28c80fc96830b4c6a74b2797862c9c0ff8d40964f484c5e19501182a2c9c5a086b1075e49741db81d50bc247d408f94790f42232c8fe9215058e51fa5a0cc4b16822d1a625c3b90f861c1a5a3c1f1168d2d061db87070f860b1c1ed8c6d2a2e09b436f80c324312c9e5e192132a0230543778b4103e22c9c1db81d50bc23adc8fa8ced0142047c64a8c4b24d633d2956c0c329e20abc411881aa4d71f0c6a28c672a1d312e1d386b10ba21e94469882129e20b1c6254b419682484c5e18c150d6249ac1d78bc30bf6540495c88dd240651743d0873924ba0edc0ea91f5023e32ba935c3af0bf61714822d4370f492d065e18b4103e241125a0d2131786540460a926b1682484ca808765255a497692e8b42a55b1f0c6a283b90f5e195437781d51d6e47d408f87552a1e189c39184d10d3646f437a91e2a4d717ec1ed81f1168e0edc0ea91f51a9603fc08f8cb5074e0b643b283450e7a49aa633c4d10c292d069098bc3182a54746338b40a08b1784a5c4d4587724a2a633cc150bf60f6c0f880e124da1aac35886b3208a319c1db92ac98cf54346a24b4183e22d0446e92149683480c63385fd2a2a17142f085dd0bbe2d1c25d8b40aa2b17ec1ed86110c1e1f0c272921524da238435887df2a29319e8ff82c718cd54765e19213182a09b406183db055e209c4709214a3ff17ec1ed876923fd546e1d9836307f9546639c8792a9b353644685517a42e31b290ac3db242954562728ae90df21acc69d521787ae485aa89c11f03a15446276926caa1f1f0c3d7928b28b71954a2d86d2aa1b1f0c945550b8baa1e92a84c3050ea1541e3b282d926821ee2a82c3b307f9540e3c994390f7147fe0a587bd23fe0782a80cabb03ee2f0aa7cc0a129f153fe2ed91e8a9fb237c46892b90b2a1e92a7dc4b70b3e181aa7cc0ff03a153de2e385890c0d53d632e86590f6553ce2c48528a9e309b414554ef8d6a17543d354ed878a4a2aa75c5d5097553a636092dd28c5539e1e281d4a9cb0e84a6d884707da0dd41b9828b05ee20b440f54dba50e20aca6d54e386e60bdaa70c365036d537e287857b0aad53762fe8612a9b70a2c1bc82f6a7c719549f15213a4262f0aa6cc8730a51535e124936ea9ab0f3ca4fc5f7293d534e1e787b8a9a321fc2ab5469a4da1be42cf94691161533e2f992b8a99b1d943c95213859a)))) (q (q (ReplayFast.packedGroup 6 0x1a046df80d51b621e046d6403f81aa36c401f83031b4211a46d64303807e03546d88303007e1134014865701aa36c426584291b5a002422e92af1b490c0e6d4846f1b590bce12c8310807f03546d88e3d1b72199401481c3037e07142098da90dea24f41818dbb0c7a1a3c45192bb08fa368420386570db2365c6c682f3004a00fc49f8995119e1b4a6c6c6f50cca1a3c45086e90012013c21b8da52ac601bc6cc94051b1d1b6606a8db10dea199434788a10dd2070c0e292c504b209340278d9d1b3210dca198da500e6365223ec0d51b621bd4332863d0d1e228c94480290db248446cb8d8d08fa3a3a49ec0d51b6200a414c81992a8a365a181c3031b89233e26b80a31b190c0e6dc80d51b6236a437a866500521ea46d6873101aa36c43c687811b3a36fca84937526d60b9c1818d8d1b2e00c432094270459104e06a8db11c7a36e43328029038237246f682990332365c402880d25fe214c6e288cf1b76104c3d4862d1cce1d3c6d08dad127a107c1bd48cf81aa233c6d8447d804e012423e42f3804e012c11682f31b2124f601f893d1b4a4ffc8638d9500d6363a13fc4cb04fd37b606a8db11b5a1e3406a8db1005237146d687870f0236eca8487a909961b526e4c0d51b6200a432a8dbb119f1e1c6d646d980724a2442c8dac882700a432a87a90da21b3c13e82990946132c6cb84131b4111f69e08d9088771dec4678dba87171b6411f427f9b42128c26889fb006636320ccc0d51b6200a413e829d053236346cb803111150356014864d0e26035433a941500521c4c06a86750d3e09fc6d282551b3201849918dec81ab10ec0cc867704fe369412a8d9900c200a4389864d038a070434d844d04c636746f693ab0546365403580d4833310ec12a827f033236fc6cc8da50b6e0e2c1c885bd1b2a0cf42ba83230aa2340221dcdb904fe369412a8d990ce6018401487130c9a363c1538e1f1d76113440b885b08761a6c33b87631b7d09fe12a827f00de2eca13fcd9900521c4c3268d8f00b237fc6dc866d054e08fc12e82631022365c6ce928925763714a9f844d08fa36b46d0864b007209fc72694031b7609f428e8dc89bff19e46ff44138c96104a747c1bf038a0a7c05b44138072104a73cc0611c3d213e42786d09ccf00e4325944d2806128c28e93d89c9b00e432592fc9c7b4aac0144e2780324c82209c41324f64bf270bcdb5032e38369d3880c9bff4f740144ded8ce64af26ecc4d10a09372638792389b6b192ca1a49fb8c7e104a49ec47b2a6521761fd87c8909f1ea46e247eb81b236322d7c29d09a202f2176c0dd01c6372212fc163036106e649e81f112ed0146389864d0da500fe0e181c50c5e18c4012402990ba16bc74780511b6a120c73c848d1d4a199c74c844d03860704014884f25fe4ffc3c08e0d1d721e340328e4d065a06a40b9402990ba16bc74780511b6a12347528e990052399c01f8e270c9600e422681c3037e500ca11851d1bfe00f409981ab05d9014674c80511cf2015c0148e67007e389c01c885d089a16dc2de81b91c1a15b40c7807d10ba01dc0288029092639e4733844d0fce1f9494492ff27a2430475a939f1d7106e606e8ded033301ac5d940518052399c01f8e27007221742268e9900a251240cc8dff007e389c2d78e8f10ba120475280291cce192c01c844d073217040e185b70b7a1f9c94492bb2806104c116888b0a3a0b9c0e680a71bb106662d78e8f10ba12047528e990052399c22687eb00a3013c0288eb0807f066401f8db500120114a1e4199aab606646da8e9904be0bb20ccc0e32aba3762014c5af1d1e00a495b8dd8805316bc747885d091236d474c89fb1bfe06640dc8e27038a070c962802908f639e402b84871d4a199c22681c100fa1f9437492ff2a724ffc2a48e0d00e238f4861831904b206dc0bb49fb8372389c02685af1d1e217474c84871d4a070c0df87871d6a14eca9b41b98b5e3a3c42e84891b6a00a40dc8dff009616bc747885d091236d401484871d4a3a644fd87871d6927ee0dc8dff0b5e3a3c42e84871d4a3a640e181bf0a7604e418282ed8f1a39320dcc5af1d1e21742448db5090e3a94320847b1cf2015c3338e99089a06e4a0087e50f0e1e343c092ff1d6a393475c953927fe1524176940d1c79217642e8e172a7a37b403780631b6a27ec73c553daa7a399c2d78e8f256e03646ec553d83820deca9e8db508d63a62a9ec85d00d239e4229956490bb21746ec8bb301b237b2758cbb31bd9217642e8ea50b5e3a3c0e092b71cce3ac401d8db508da0dea758c85d1d4a16bc74795551cf22154758866508124adc733863f038606fc0e28fa1016e558c012831704fa38f410e8ded1c4e016415380392a79555e37592fcaaab217475281c12aaa0dea95bc047256d55562d78e8f08c2114c6da8e6700764ade266932a90bb16bc74781c1256e099473c8db510ba09946da943d9bb22ecc06b8dec93f7117c74c485da8aa399c22a837a8b5f070c0e295591bb216bc20380472abe555473c885d287a00944fd82652aad50f6aaf943d2acb0994752543daabe019470680671c7a555473c845927560984726485daabe16bc42e80832a852176226943d1bda555473c805b2abe16bc2458ea50cce4c7442e88190382087c4b48e3d018608faaaac5af2ab23764023955f08fe) (ReplayFast.packedGroup 6 0xa0614087a0ab8f106494b54d782d6535aae2c6550da1231641a88c4ab870ebc35888b527121e829b7c0632651196632c86d08f7b1da43de42bb85764dbaae0c5110bc6106429e55bf8c4a1b42adec16b02ca00929b5c79926d54b0e2f192c2ab770024067558dab1a3632adcc3e1289956de39192650e9d56d643f8552aa170ef4094950aab67029c35985cf28d156c611c8332a7b336e41de81bf0bd65064443829b27b242faad7c6b10dbe3acaa68c5f70ed2213c2be850f028a5342ad6d20328b956ae465945ca31f1d948c755a9861a197418854bd90ce043425985a30a49523e1f294bca40b0b6c90250c7a18e523a3d3c5d50d5e1e9aad3c0a70d6a0a2270fce1f070e546aad2c7310f41568e351839a905f00f409948238bd21b143d9432187b2208c19042a587a247f441782a50ff507b630081eca4331b7c1ec92191ccd56861ec86df055d567e1f0920aab3b178c26c50c7875e36fc9c490c6ab3718040b781ecab331a043b855978ece143c2bd814b0aad56563418770ab270b4c3e347d78fae01f2ac8c5bb0b5a14fa072c0e51dbd563e2ce810d0a5156361828c14ab17170c04d9320ab130b3c3e7546989e20f6436f9468ab0f1a2413455858bda305418287b2ab0717b4939829d0f6556060af94d6aaff0f4444d557d8c5218bc371557b87c20ff2abcc5b30156027aabbc765226555d63b18d08aae70b6c199557189e212daab7c1e900d6482aab6c3bb025202c40e8556b919655a68fe884eaacf4d3c0f255658e9e0c3aab1c06502e5557e01d808caabb19dc3b8555b80c64d3aaacc4f72aab1a3437d55518a36170aa97c3d9293d4efe9df952eaa7f1b7c35784f124da481c37c85ef06de22bc90588232a7d0bf617e839aaa9f01940bc54bd82d652f2aa6c5f71ccd49062be9240aa9705e4aa2c2dd01e20c32a9fc0c1055d54f61d287a2854b0a943db553782ba06c2a99c127062554be33e8778aa5b0d6412f55298d560a2aa85c233061954261c482a0a9e7048c18654ef8d8a1ec2a62c5a90ad9530e031806b035d52e634686fc821f058421f85708217043c000810aa95f16a42dc84e0a92312bc87954898b4e530a918c3bd283250dc91885a70b8a1e8c3988e1f29120e1ca48432186420aaa453c159114d0a1e358826d050d524e0a994a2864b14449c842a586f20a941925491a41601149a5548fa8323462a01c0c92805463e39b858f231d52061258268a8df5134a1b544f88325492a26d20b01264c82a1ec74f062150d608b81290049509e2f1923e9ac3130c6b0542382da07a29e8c49d264148de8978c25246e4f42a0ac349175950361c78381061d500e0638024a49307a49248178a8031ac461253ff97ce44bc5e553f385ba00929f8cdb91a554f7604d809309b54f6608b8024a7a33584a758c34a783126c24e827aa773011c24b539fa3ea4e7c0eb53ab879a0f245d653a780de124a9cfc04301754e2e0eb91f500864d2a9b5c2df07354c8e2038409091d09d61cd925304ea18da990c1e924164c2e03580cea58b011c21652bd803605e295bc6eb04594aae3948636a47f106426c523b813209ea91cc4190a8548de2e8923a927b179c49e50c78d6a431a908c0c1241548161f2839a9b730ef46dc51b18d5e13c4902912f8d5e542a863c0a70515430608f83bd03b142fe1de91f49f430f64a404831808620c20e7c5b9039d1e461ea87909d77013491f443b88a610ea06ac67301a93ae633495509d6b06fca944eb180aa54b2752c45f2a5d3a662e394f29d1f17cca37443788b210da0a6c05d02990a6e005829a851b196c1464e6787b2531231ec5f10c7938f62888d529c3f0ef4a484dff8786524a6f6c3bb291d138e23a84e29bab00d48d84dd380aa4fca467c5fb119d213e1ea884e9b93018475d4dc588d64f422b2c67f0ac90c6e032831a9b7f0ebca774db98bce513a6ccc3e125ad365e1d292369b2b44bc3bd87830f02445a443c1bf110d21360e0884c9b230edc0ea429f8cb20a7a181c2ff060509fe32d827e964f0ee45934d8d8bda52e2224c48b277101d603a84489a7b013485f4ae787c254524fdc5ff0c2126560eb9527017524f68fa81d701264a72467c3db0f712216121936e909f17dc985428d884a17ac14646d9878252ba345cdd51ba6170a190d1fd0f761edc2d083210ff519962ff87c50c2518f62bb924089ab056c1f2833289a7482c1bd44c3874a517214fc045053e08da23ec4c309a6170a21dc02f0c7e199c21d807d0fce1f9494492ff280615eca9c443b8cce00bc31f858f0b0a4e2ca01441386e22212181c0f325dd09fe02593f08333019407881a502f103569ff84d52865016e32a93d8804f00a401387171b8900fe1738752804f0c0c06a8db10052553401f86250c36198c013863d0d1636ec49e884e804f0c0c06a8db10052009caa68da5007e18a402d81991b5236346dc867d1b7e10ec6e2405b809e198c13f40278606369406a8db12a9600fc01383031b4a016c331819904ff215c98e4199807e189430d80d51b6200a494492bb04fe066436940279b520c0c6d280d51b62116402d803f004e3e8202dc06100b63664aa78d8e804f009c1818da5007e189430d866301aa36c401481bf263a215c94492bb03321b4c25189fb1b422b9c025841b084619041168d911686041c69e4303807e)) (q (ReplayFast.packedGroup 6 0x2ac41048b5923f6575428391b69563061469141cb830a072c69181fd17a9074e2f5811d03a522160aa888487a30f4410481fd15e50f4659d81f11779072e0c2832107a20f9ca8a81cb1a4608241d28b591a0635d4466884f24b648c2466c3cf1a0635d4b1886f7980e213a0e5c3d1030a0c84a8e9225018e169c691820916b228ccae7837f273e088c0e543d1830a0b52190c18526a50ac61d2834128da0a1e91a930483970dfc170888728050616166818506ce0f440c28d7b039630fc5f481f107b62d9c1db870707fa0f7c64786df04da030c157882711c258020e5c3d1030a35ec0e58b7b03e20f6c2fd8b05076e36441fe8c3507be2fc436f80c31cce23744709203104e51b41578bfb06de50649a1923683970f440c28d7b050e072c15883df2a360ff45ce83b70ded0ac635883af119a0edc6c883fd070e2ac41908c47023e50dc70f830d0142569411282b0956332746298d07283256cc67e48cd875e22bc19087b7965e07c45d641cb850e35ec1d783d1030a0b1c9e281cb1b221edc1908b8d190652dca3647b7975a314cb0580c31199072e1d781cb064222ba143c3d1030a0f74383951b076e0a1c5ce86f783e22c7a158d38905110a1e0c28707076e35ec35883d1058e22bc36f83d905620a1c46e88b10f6e1e0c37b48af971a07c458943d1830a0d9c457818507c2546c5738d7b07fa0e741db8ab1187e335c5b38d0d1b1206ec1e882c7191d0f4613683d095630f841fe83b7115e0614a8d8ae71af62ac464e8cd317f6299c58f4ab19af60f841fe83b7073a22bc0c28ae7058e2ac45828bf118724964aa64ab183960c845898c8914cf55ac1d641cb8d624f145978c530146176413681cb056122be0c2835d02b61c1c1bf84d51083094c0da4185830a4d62412c14b2531206e5ce81f7154d0fd65c681f715390bde5d681f715610ba65ac8203159506161f08d7b030a0bdc5fd8cd705d20ebc1db957b058e0d6c623832119390bde1b0950485d32a9c1018b1e830b35ec17483b72af60b1c130833f06b64f140c28c3f191e3434b0083a704da1b7c16c88e111ca21044138dc301ba0aba0c2c3b7075606145f88c53153a1ac416c949b0e7253f4641882d0bce521c17b418587560f84a9f83f506422a3c39c818486431b7c358826d0642206c45794f101ce1be21facc0519fa09b439c927f0142570a174c3e11af62b6c92782e928460fd46bd963d15b61ac41d582c72c761b7c158826d06860c8453388cb07590ba656d8d7b2c7a1ac41f0835b058e58ec1ec826d05620a1c41242b185620ba4893563d951e080c582524f87fa0b1c19f835b249e58ea56dcadb04062d9ab1dcb1304062a72927c3ab2846493c582963b0f41493e101924ea8472cbc1018ab0a823058403181b48ffb1804a1141cb83761ff4a0881caac77168446547bd87aa1ef2b1cc601276558de39b8ccc8f431ac43d05635873e0bdab19c6b11b2d58c666283411a05074e05981d2ac5f549ca0148ab843222ac11e562d853a0b52b15c3a50f4916861d582a5a3fa0a942d092b8ac53574caaf53078d024c1a9e8c5b327a11f6613683a70fb11e8639c87a0a777189c9dd56279bfe0b520c2c7650309572e1a182f6ab47002c00d8136a8033054a938136a67352cc6c683c50f2e06fc1f0957b24e630541ad8303058e0b34ad1526f87ba0d6c1fe42878d620ebc90182870b361e92174d26f0d3e4ce2143c26d075e4a1c3ec82e9050d30f661e8d6b187e1acc6c54c3d987a1abca004c3dab9630f2b12c24306be1352b0fc5e309c2587c26f56238cb61d52ad8c01d002e032a1bcc7670af61e4a154c37905ae56c4154562180360054067561f88321422b0ec61d0ea1586e39e8d828e4f1c9c3a85619808604c2b0bc72d0a320b92afbd6172bee329ab0bc34d068a3392b0ac2e306690bd616c82f4ac2754543b956118c5618c4371560f8036003405c560d803602e2a4dc73f0ba20414a4d560b9a1a51b468347bd8bee1ef2152c2d90549582663d86df1af5493e1d481bb15620b6492782a51195581e0a29298ac0b0b8419b56038cd20902152c765054958066478d0d2afe362a925c45f0ce6492aaffc44d0a1157f61a68bbc8e771dcc343473391ba233a30cc7330e761862afdc6790c6d57e62878526abef0d2464e559b87ca566aa08c2ef05d6504414247fd874e1ff244dc7232a421dc20c2c1851135484635586b30f622d3a412c8dd104a1b7c73382af0bde48429e2c3d907aa314a442c2e111091ffe28a851305c90f461e886df0bee4f123fec7fd0ffe1fec41095f586f20ba4142529987aa1da499f884ea25b195494c42b18dbe44b2156c2b106ea0ab2af9d25b293d061616c88dd11be20ac41987dd05ee0c9c0c28792abe300f409855ef8c361d42a5ad461296957b60a982e4abd703dc17255e98c9e1d42af3c063019d5796241856cabc7007400780b8abc3208c3e755df877e56341fe55758eca55d2aeec71d0f9d0c560be81ae81af3eb479380d71fe50bce1798314abb747f4a6955d987420a2aaebc009026557569ad8d7aaba7004c00480baa9e7007c00880b6846708cca7955d1877e1d2c2f287b2a52f108c0979296ab9f547415a84d4868f340c69183471595449625a912529d548de91b8d68ab9b0b2c3e355cb8d6a35a22abc5970aad572613b80ad2619) (q (ReplayFast.packedGroup 6 0x11a472d56978ee23902b4ac7831d015a4e72380611c651dde3078776ad231e0c3c08e48ad1f186c3b7568d8f361e6410e84070cbe18dab45c7891c7d5a263c687811ca95a1e3c18ea0ad0b39dc73284551b655a0e3758e4cacd30ee4b3441338266546c09c5681876e07421c5c669071559fe0f4837aacfb17fc1f081e8acf759ecb3e8f56a0d70bbc178906aacfb450c2359184acf759ec7b8845522b959ee228845f1e8d59e6031808ca62f19cc98b466b8cd61f4ab3bc2f1229908be01c822eaceb178c270567384162bd2b38c5fd291959b6b3691eaacdf178c29e55d7802a575a93dc039289649ec20b566da39a147c8b4566b8766586c1fe47fd87c21ff2b34c7c30f5d54ae2ed9208a7eb54ac367879b27e9581e16c9606a9070b6c1ac9482accf22fca9e43718b121cdc2ea850f0be253dc4478891021a480c29287a30f3e0dc42538882accb1f7c44a566387721f04a77566186820fb2b2fc679088559761cf965b869a35823a3c6c90e8e1eca9a0c26d2682399aa6cd46d0e7e5362b2cc3db03c115663b18558ab070f0cac155978bf2565a6a9c5e71aa510ee02b843a9d4b00b4752429b837e0a6a6c4c3d31b1122161af8884acaf0edcabd5493822a524ab2ac5db13f515960398564aca700b4077550f8bbe543a710c06b1c41484e1d29212a99717dca6554db874e536a679c3cf19e5594679d84651ecd593e187931f061959361d787a2ac97006c09956498b122bbaa11c1132845591e04a839aac8b533c5d54eeb81d2038477556439ec6037480f564180e24db2b1fc013001202da962c6850c6d34c669785771a61135e26b92c484f309e4354563d9e46114c792563ba1ee11548805637ab1a569679d95a51ecd58c61df87b2ac5f17cca69561b870e0df4187560b8036003405d560181ea04ca47cc21511f157f62f687b2abab02641cd55cba6f2137aae1c46d228948160e0920487770eec14b830b03a156eea1a91f4ab63103431986290ee215d2ac6d58d22a611548bd55a9ab1a3cecad2c4531e955636230846d226d55de2e485c71a2d55962e485c718e1508e28c9422aaa33c3421290ab0cb60c4aa9fc5ed24e6024c4ca53b58caa4ed436b55058c9e194c18754fd8ca210aaa78c305104521b683a911906464352424c86d109152de2e685c90b8e2d2aa4ec7651659526e2bf858917b528662e485c7143104a61de8129008e074216fc2dd07260b7caa854918bd61362a43c53f0a821d342145457843a087c134543d86ca049c8f95429814a2b7aa11c2dd28514ffe2e585cd0b922d4a599c21504162cca13ac3bb04e94fcea489108a7c745bc8cd84611eb14f1613f830ea73b195c21252c58cae4b129acc3bb27394d4e1d183a1074a2c22568c59115a14d4605380a315d52b462bf858915a14d261058b24a57b06940f452ad8afe162469452ab80d601b4ab952598b96172468e524f877a06fc91bd25327e60e6a918c6270c361d3a111c21d044648c291ac58917c148c631a86232ac92dc65b8858b16ed48462e585c90b8e35927fec60314e538f618887232b5250f270fc5f10aa5385e00992bc91f3084447c4dc3802a002409c4d898bf2052c0f04d61879e301ca4f4d078c6618843aa481da9e2207473345578aae49c25b3cd8d27c652ca59dce6724b644ba582c2d90fb12bce0fe8b9c95b7057c1248338956307543aa4a7f8cba1d42466c8cd2c36335a466c7392c6d22be2f38e3c905b00bc70b481f8bce075a40dd02b1ffa1e2c81f47b7a05640c43c68ffc819756c406586368f6302c408e81d086430cbc190472b801656ea351c00b001203322d0d2452556170a065ce27003e032a1facb1f0412329a190c0f7055f1cac17241cb868a44c20c2c18507ea37fc0c283f524e602841908c1501fe52cc3558d8d0e6231ac15781fd03960b542d08b7b173a57f4a7245a198d60f140df879707ce494ca8a8a33185a0bdc1d088cc87eb2bcc1574321a6a20aba17bcc15022258bca8e42af9a46072e16682c7030a0bdc9398d8d0772072c3838c15060652cc0df87970d460e6c1f781850772072c38393c505ee4ce493980a129661aac6c68c6b1b2235ec190952127a60fd45fd82af188d0fd61a29576864330146298c9d175a1b7c13683a725590bde0c281cb1af60bdc16383b906420fd438387b7115e0abe13686df07aa0aba1fac6ab24221acc3d881f117950c8658281f116f50bde0c283b903960f84174c36707f9072e0c281cb1bfe0ba20e5c1851af60ba416392730142305407f94b30d56363439883212b1a4ce41fa934910360f640e5835b05ed0c861dc83fd078e0f841ee83df07ea185c17b86df296637fc355934904da0abeabf88e1104e1f7c15780e10df1072e13682d9074e515ca7881bd103e29fc41695ca830b35f40e5833f030a0c8453983d1156207f41e783a517ce0fb4423920327fe47eca0c8b7b2c662e72190c1cb067e35ec19083e71562082410783cf074a0fb44239203225e2b2c5ac8d592a2a50641af88cc864306140e58d7b067e168410483cf074a0fb44239203225e2d6419082d523f64a7c6b045a1830a072c6bd8c5f07b20b5456d91fb1a321754a9f83e50b420c8256dc18503964b8c59d85d906be168662f8ce5067e0d9465385a12939072e6be81cb05822b6a579c20916b12b6e0e580d32c12) (ReplayFast.packedGroup 6 0x3ae6320868e9d3b1d2ca414e89875e1ac42e587a49d030edc49e4e7da8ce584a737c6550f524dda735c53f29561502728ce511cd639bc237908303ba404a737d08103ba4042735c45708b24332728ce5103ba406480b845d201d3946844907f08ba421a71ac5df2cd1381e57486109b83395c3c68eae9b4f1e243418e9e9b3716d42dd856b1b3637046d38daf063e152c6774e059d56392c3c58e969c073a6c6fcc78d1c9d37de3c28eac8eef16d42d687769bcb19d433b8ebf1d3a1e147284de18f2e1c8442e438b80aa0e2a6eec71d1d79374e33b843a8d071e1c3c68e5286571e64341832a9b9f1e5c3e34dcd9d5e1dec7634dab8dbe350a6d1c5b5071a134a53fc79b0f2e1c4436747798ef2369c73784711ce51de63bc8dab08ae36ba3bcc45b08be3a223bacdcd1b4e114c6d1467f902a20dc0fe8352887311bc22b8e7684b31e6c33f870d0dc508d621c8e051ca5017e3cd879908124b12015c24d04b200aa026c7992b3100ae12e802b009a017c3cd8799043a08d43ba84090c6e197475587790ad21dba3bcc77f1d591dd612e802b046a5a3471d825b1cee5a143ba843b8f321dbc3b88549063210ea11ac2350056097471d805f0c52186c3ba86810cfa1de40718dd69143117c74b47799d5239dc12d8045052e08dc3bc8deb1cf2113422d9685113e3a323bcc297008a0e142d6821d00d6024cadd93788eeb00ac12e804d0e93380c7564687859a1f2232cc76308774bd498b42358056096c12e8db283071e6c3cc84092bf500ae015804d0f321e5c3c687891d3e19743a78a7f06165642015c04d030608d401584398f1a1e2474f402b805614ec21d402b80560a663c68e3880570a6423080572d1a198c3c687831bf63a84015807d08721f9221dc65f0f321e5c3a742998346065c6fd4235809a096c3c68dae8307197c203825b009a1e6c2df83990b6a16b410e81831b4e4c1c3c18dc08307060c11a8e7b0cb21c5c74142358306013432f84070f3616fc1cc85b50b5a087498382350cb21c5cb4d42358f0603b20c1c04d030616d432f821d080e16b43cd85bf07324c1c3c196891d41060e02681832d1a017c71b87831d0219f473e823511422294374833b1ba637940358e7309c6038c6fc8dd1052e024c75d42359d7211d47394183ad1a1bbc32c81831cf61bc473e867d2d29060eb46865f080e1e6c2df83990b6a16b410e93070cfe1e0c75f86f101d9013602f825b1b3e38cc0c18e452d1a08d472386790cfe392c72886872d1a19fc72886791c9601cc0268407043a0a6445088a50dd20cec6e98de11c92138c6fb80f1004a024c0718dce85335a3433c8e4b0eea0a6211ac23504ba392a11ac1831c8a5a3412d8d9f1c66118411a82992176228214cceb91c9e196438b8e56846b1bbc32c8e4f0de2394433e96911ca9060e0c18e4704ba392c12d8d9f087639220c1c79b0f32087420481831c96194cafd41839c66017c12d8d9f03063954338840908da08d433f8e5105324be4343c6ef0de21964727429980aa229419d8779033e392211ac79b0f32087431b82350d0d060e3cc85690d021dba02fc25b071a0e4c199825d00be367c7198e4b1c0e015433481831caa0a643a48e451bba229419d8779031e39226eec79925f21bbc32c925f1bba393a3a4c25b1b3e097472587990f2e38147298749046229fa702c7871c911d262da821d080e16b43cd85bf0732197c9838e470e9237dc01595491c910a6623684611c8a391c340968c8307096c02f8d9f1c660154703825d1c964eb440b833b05321dd43bd8e530e9237dc01581828d0f1e643cb877b14fe394a14cc25d00be392c12d8d9f059e0a6472786870eeb11d472446878c7638cc70393ad0dd222843ad86690eea1a3c3438ddd8de2394202fc05f1bba3812707c7210f91381612e8e038f0a3a5a6eec78300bd19663cd87970cb11a1e3cd93188cb30a6432c405f84ba0e4c1c6833304b61e6402f86872b323702343c4090f3616fc1cc85b50b5a08743438e3b1c0a3904029818d0d024c1cb46865d1c6a38fc3bc8e391c061f9a343c0550d0e1a047568e0f2752063440b833b1bba11d4750477988da419a343c05508121e6c3cc821d2d1a18dc32e86872d3e1de43cc85b50b761dc42b746878d0e382c7328eab031a00bc03e87e71d2e380e9448dc48d0f1a1c6face6508d63a5a343c47508da398202fc25d07260e34199825b0d0e5a34b53805e9b9b11842368e5a80bf017c3cc8dcd0ee237026e6ce031bea3732701c7990ee2383a6fac31d031a37d444c93a91ced37d63cc8815102e4e6419d93af00fa152401787791cd537363cc96968d0f096c02f825d07260e3419986630d0e38ec6cd8e051c6e39042308dcd0fca4bfc9e44dcd831a1184071807d1b9a00ac14b8df50e925a2a343c25b00be0974343867d1d5a37047078e8108c24ea40c6881706763776071807d0f1237740158ec3052e1d24701468784ba0e4c1c683330d0e16d42dd96a2ad531d8c62849d38ec6274a3bace331c0e391c3ba8e54ad4f5a946d78e7308aa3982b52d6a51b46117c72d56a588a211ac6d3555d8f32557272ece5d1cc2119474456a38ada1dcab50ce4908ba391ab4fc7891d853976234846f1cb95a760eb83d18d860f42b4dce570f063b2ab43d6892d0e3922b4cd69908a6117473056999ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x46ba7c4d50129d91dd63ba96849e5710242038f2a92bf08544af4915841607fc48a4f2b8116124277dc40b080e139426c92c491db07fc10888ec92bf07fc4af489590d62252772c6c529653b5e0df85eb248939ee1aa83fc9cd3188431987511b721d3a72cc76501d938a63a894be9b1f1024300815d2a4656c25d9c73d2485295e2f683c5296653bc3638994937726ecb1d8f2a94731f04512c6c71a8928863e0888894170f140ec4a038bce15124b3c3b312cd12d689786af11a621ac25a49bbac7a118423690f0936f171439b94ba93571f3c0c2499d875652824b6c2d11251259e16d83550621252616d835507ba0cca3abc7b90dbb4b6c30342b7a8420adc28087570e3a185215bc9670eae252424682b70f2e259c4a484fb0dba177c008801f0c2217fc4ce927312da24da4d3c9a71dae03747c549a781c60364773499d817637fc05c46dd80320044991932b0db9262e4fd837a8fd7036406e8ed48dc73b940718f888dbb2ecc17687eb1b1d0ade51c8a3f0c5e18844c586cf12ce18a437187570d121b844ff8a15091a1abc01486dd2646479c8e68f790dbe067c06e89a7120646c481a83a507560adc4f0951b136d1b763578409080e00ac6db8eb31cf639a471480570dba4c7432591b110ae0eac1d792bb045d262e4b386290eae188427d869a92db07c44b649678812101c4a4849104ca1d5a4a4d3190ead1ede2fe856a8eaf50843ab8409080e124c4f0820f0116240a3abc2d3275e188401180110c66280c30a8a0b0f6e36642ff83e12cae4cb430883fd0bbe176c72c83b5076604cc3ab896714ae28944a4899d014a1acc77d49678c42004411b898b080e59b4867912720d626ea3dbca0314161edc2ef85e10c2a3964ad48019003e033451f8011003e02e48ec86af12ce07c449847b7803e280c30880190c2a4ebc50580cd0bde1394317862114422c9c1dc86ab0da60ff416183c70f6e26ac93686df134d26ae4be80c3135528865058a03275e28828eccfdb01b240d2510c62f0c421b3cacc912723ba1e348e64a0b9406185427d942094071b842048407140617745749331091e0dea501c7c3275e1b843178621081218cc20386cf1442123c5058a1113f21abc1bd93310bb61d3c5018737224647643c691c894431f0c31786210d9e288499181c1037e00a4ac695a992fa07c44a14a218f864ebcad44999947e262e4c58a210d6a26624c5c6af0d62262aad4c62f0c421b3c6fc95999472563650a86af147d37e674d8df91d4d508637089fea75f1b844ff8409080e0984249482585b2209296ac5fd0ad942ee1f094209cb71e5c3e44e598c5e188426793ae94ff128c20b46e18dc24b5472c90bb14fd3966acc87212b32101c20490bb2a8e4b543708e5908ba399499195fe9cb356a4acc8721089a566496a84070812396472d958d2b5142ee13290baab534b5485d86e104ca29fa96ac6e108c611a4228959921761134204840704ca551c73b917126464b52accc6e12176101c132959908a211748b255998812101c8a1846923194f262ff90678bc2184253fc409080e29fc89c846f226929fe22e8457228d1b8685d84072b321b8413293c88dc342ec1328a7f0e42471cacc8453080e42ec53f86e12006094c38682c921b6419c8ab4a7facd2101c20495472b32113453f84532cf529feb34840714fd1b8620386e12b5259a453fc4092a8e1134ac691c68dc3006400f80cf2b32114cad484070dc255f48ab46e1854629fc203959908a6455433390bb0de21a7412990db00c21b8411f561387ce5452ad4c019003e0b240674a7f889a584cad484d114fd5a262d391f4ab535a24ad487110e2a471aad4c40b2b52133c206961321765a24b46968b0b853e662a88f98ad171134b458508ad1b099474b568ba176006400f85ff019a09947e580d920455a26b099599089a102420384532d321c64b3dc4070a124c8c8ae55a9ac26113453fca7f2b521c548e3959908a6101c8ae56698812101cb4c8e96ab5318bc31086cf0f2e56a253fc6210e2229fcad45613a176102420382652a8d57ee12990dcab53142c991947aab3356642048407226e42ec132917b08ca45bc3909184ab4b19b4a1955998812101c89b844d0c521884acc916f08ca1a6c8bd5599881239cc738844d2b311bae37592f0ab334614ac6d3230a114f269e4914508a6466a9e4c459089e454a85dc40708124f24a41844d0c52188434d840708124f2485d94830e3659eaa41d58d08be11d42359138a79342ec9e494830e36569420484072b324eb6228845d1e7942ee85d93acab4b102420395a4a793101c204844d0c5218849e495a90d363d9a9e4c6210c52113420495fb08a24f22afdc6210c5211342038f3b08123cdc22e869b1e79566679b954988d23d32a41c409080e59ea9e4c4690d363d329dcc4d1053a02ea9d7c5df0d9d4eb62048407275a3cec7a5844f1eb14eb62048407275a116c2339136a75b1024203914508aa45ba9ccc79d0f8d4c8e205840d0c12182c2e153198c52188434d50bba176102420393191e6e115c79c531988c611447a450bb88d642ea983c5d929621fa297cc3e703d14bd60458492945b17c451652c5942a13b451c50bb8812101c238845f2269422627e9322a0cf0a9c4d345238a46105a75fc03b2771042e0e4819302153aee30d86250da5) (ReplayFast.packedGroup 6 0x16d4b3f8053066e10ec746802b1c4a392c1c285ad072619647328e970c1e06c4302931f061e3aac17884f719a9196674684631d2d10ee0158e251c960e141c987210876096475486ad0cb20c3c186931f034a094c7328e0b1c76192c01c866d256e50ca356c2591d5201a40158e251c961e6c2da838d0f2e0e4c17882ef1d5637f498f81a51cca094c70581e9066638ec18e866d2866204495d8e4d04fa5714753822b1bae19fc0ee93291bd519fe5d786b11761196674b83850b5a16ec33f81a51bfa47d432c8e650a7e1484660467f82fe392c2da838d0726382c0f48253066638ec18e866d286619fc5c8443b9cee00ac7128e4b070a16b41c985bb1d2e10ec0d2830d1bfa47d417786591cca14fc2288521195d19666fe802b1c4a0e5c1c280412a620cb475384cd1bae0a840e4828315f510ee74b8e770056389472583850b6a0e341c985bb1c1615b40d8967f0a9a11441298e65066638ec98f831d061e3aac1788c9a867b03740718deb1bae0c5c30d889e866f014c6f0805307f61dda198c3fb1cb50cb62d685bb268d0cae28e8a7e807f08b428e803e857b31e436f8d76831f36ac632405f8cee1dba029c053031e3aba029c053057a371a029c05f06620cac72180531d06199c0158e310b6a0e3401684610876186c33e8ec1066e54e42a48773065a59fa19bc02b1c621e6c3cb885710b64aec452888b1d7209f437786f10da23af2198c0531d060af46e384611d960cc472183370632196219bc0531d0611840158e31005a199c32083370cb21d9c19e953926024bf219ec27d0d123734230802b1c6200b433386410802085c3cb87670ec254e442b885b25762274452822d0d5a3ae41738ebd0dde44b219bc7970eca33d2198c25100bd014e0298ea2857b098402f418f84c6017a029c0531d9616d41c683930b76063c73683311c2215bc2a780751c860cf41918cef08d211ac75782bd1b8d0cc60298ecb0f025144757418f80a6063c33c83311d95063e0298ecb031e0cc63c08eae831f1e6c3cc86511c4e4aba029c5b5071a20e4b3f80531d5e3a8c34088710f361e640348e271b8e19442358e6c80a71a0402984471b8d014e41c8e1100be3a8c0158e31005a014c0c7847500fa1f94374832b009a390c18c960280bf017c72b83312aba3b2c3c28ea280bf017c198cdc11d45017e49b821f06623a0c02f8e57005638c44968dc7005a193c3288ec71cda512c40688531b8a3a8a198c937066209547574331885e24dc3cc85b5071a0e4c2dd833124aa0cda198c93706625a6a49bc3191cae00ac718892d1b8e0e341c98e43066a0ccc41c8e832186205c19d8ea51d4524b672b8265125a3aba498c03d00ca0694046492d8f1a3a8a494c5110a79248626b96230f65246e00693a0922b245448d8fc309523eda48dc4ad095e451248ad19d1f9a12ac8aa42b7823e531a008c2b70021240e3b18cf28f771cdc8f5401194660854008470d90e621a2380c7370ba2532a144c0a105111b8627986dd1ccd004600889e08c6716b42da86128c531cdca65440787ba101a26cc355259d10362f98e6680230b34008440b8dba533a203c355288d0046008840c80471d8c8e7401fa99e006696d94f68023136415b801105a6141a008c2d30046006476b85ef00220edc163836709b2139415b8a330f8e55ec00f81ff129e3e844a9401f83fe25f2008cd91076e1364008801f24e617b463580bb09a2341c3d9402380460b4ca7982c709b2139415b8a330816101c48a8ae7145a1c34105891b12863e843559279126118861ec934080470adc51984d90f760b4ca7983670c52188401180110c661f1c48a83e115ce55eca8d876f06fe1d4437091210e0209548f983350266274c893899901d923b62e58703a4e215fca3a4701841624b2376c5f31f411b5e2e586c1a8ea3a22317c1a90ae113662068f2b2841103648182b7042228ca204c6b31f41006615b8a330c5e188420484070f2e1b8400c840d09b21b5c360848f1bba136438046c18c5e1e5c31086d70e06262450889f90d6a3a4226cc2b71466006420686e10b5a101c20584d913fe1c4c844440d8b5a1e5c31786210da21b0437640198dc216d41c6801909a61034a9a85b500320e3415b8a332416022c476440d8e3e006412a8797056e1b843e3840d081237cc7418ec11cf2390a00cc019003e23e616380ce8f7718bc31087190da11c063cb8a3f142a1ad44c746ed8c5e1e5c31086d70b5a3bec4cc8e908db7496ca7544dd8ba2143c08294d8881b103415b8a32881b0854376840d041624a2206c6ed11f213742068121182a39a226ec6ed09ba363c4af44dd89ba2864376821513ce1bb438085f30db627ac2bb86068e1b082c4904703942a139c4ff470189ba13bc50a46db8db6223c8fe87bb079e2782376d57d0c5e18a4376440d880e10340908a028ddb0b2c37644ddaafa102c20384dd0e021c0ca4847018e1a55f237fcf4713063d5a26ec20b2afa24dc204840712da137438086ff1f16123c496496daafa13f4370892c89bb55f420384dd29e608544b649378816101c27291792922082c49b51798e0655f2890d179239a478c3bf9120a39b1dec3c49132a2f344c48f8878323c1260e2298f749263250c3598930929f253c3588982a24f102c203967493a71d944e94f8b8812101c8a8917908a6)) (q (ReplayFast.packedGroup 6 0x20b2450c3a11ac121c639e94ca90b751b494294f690b30edc2f088ad10b247d232cd20b2ade196242cd67d0ffa366242bc5412a7614f2416c5ff25ae00440f44807805a0154aab8240810f021c04080248ffb024c02180108fcb482c1be81d68d3f177c2ff83c523ea22b4a9392d703d2024c008467d8cfa4a2c34f813a8ef301bc22247779dd6590a3bac5fd118d1b9e02384d7085a196c3d946a18d42025c250401180221b9a3a4c0111d011d0e00887fc8e830044add4275802209d236cc011246d1aee008924e8d730044a1a46ad802256f2345c011114d0bde00882f68cdf00449ec466b8022500a32cc011127918de00886d882db00440b6460580224a6a2b9c0110d71135600886ba89a700443a1443b80224a7221cc011264d0e0e00887408277004409d433b802218da012c01100490cde200866a865b19a402a802d065a090419b834b00f90cde320941f0fcd0cb602a8641005a204440b92bb067608b41a7807c85631f1c0c242998a1e01762e894d880a70104213403f80a600fc19b805d03471e642da85bb24aa5a1a02ed2a900a700fc3448337005609a401f833700a600ac0d18721059e017421c838308760a646e580e701dd0a662d685bf00a6068c390871705920b3c21c8337007e017403183830876137c2dd85b525620a6433482d30dde1e5c1c986411d72228c95d860f09a60234196853f1f1a0dec599822d09aa35446888c6919e20ac46a344d3810a4b8a21dc3850b5a00ec8fa937885330a64719438392620e0a21cc053066e00fc0d18da300bb004416982cf05921c8438b83850b6a0e342d68e5d0082183c21c920b07a2075c8fa931f00ba02340ea8111085642ac3119512887316b42da860f00820e141c68063087224c40f4934f2d3910e62df83850b5a47d4ae5832c870716d41c6967e80bb01a402e4259a2ce15b2026c5b50b760134b5141a3807e0cdc01583850b5a1e5c1c985bb03460964498830d2d0e0cf63a993750a7d096612c879b0b7e16d41c685ad0f2e0e4c2dd8333067a392471c8e09063a4ea440892bb25e237ec98f8e611c9a09f4ae28e9b04561a2c0f4837b0cfe5a640ee8069265237a219ec39300561e641c287970f1a0cf4186838300560e4c1c2830d0b5a1e5c2dd853f0ea50cf62da838d263e3914234967e84b300ac70a878d1c45068e19b8235007d01766d396a0807f00fc132805c8307060c0d18bf70d5e2ff20d1c6b50d6232f20c1ccbf17fe1acc66c405d807e014c19b805d1b5e367c38e802b0f320e141c68797072609540c18dbd2bd2488c18686770cf24c7c19a96a51b35060e6d7878b1b3d017601f833704aa00ac02e8e2303060cf40d18e2c830700ac7098e15072e0e341c9847108d6117c0778e191c3a50ec12c865109a6060c6ef82bf1c560cd471782a7063e267a0d1c02b1c26015470a85bf0b6a16b42dd930f1c3219440d18e1b264a374c71741a38056384c70a838d0726134c0c183351c5e0c7c4e3405d807e014c19b8255005a068c19e843909a615cc02e8ea11caa10ec720405d805a10e4269857307260e3419a802b070a0c3c02e8e491c720bc418f8c9480bb19e43c2805c8ae7394c74f8e3f1d863ac498893e489a70e341c988390666557202ec02d0e3a394c719805500ba1f9ca24405d802219243cd87990f2e4a2495d885925fa391413e865100ba18dc7278a070d62283221cc02d0872392474f8e732896015c0ce8e0c887300b42da838d072610e47238e332d26067cb3f84d306f615cc03e85490a961f947108e5509aa557221cc02d087239fc71b843ba896201c7584439805a015c75287e70fca4aec97f944b0cde38fc6e98ec2867b00fc029871d066e1e5c91187c91bca0b1c0c741a3807e068cb53877928aa16fc2da85ad0b760cf4071868a867b117c0718dd0834700fc029871d0cf24f8418b81a308d603746f141a381ba37a206ac1a324950176326805c80e32f3c1d78b7280bb1c3c368403f80560cdc02e82690b6a0e3401f967f1b6610ec6fa833d1d1a11c474b403f9c9600fc41c8748807f01c410f802b1c4a36cc0168e4b0f2e39dc02b843b01aa05fc03e87e725124aeca258eab08723994325803f27bd10e60158799070a1e5c1c9931f0cb60c343a840d59c9610ec6d9843901a910ee73b88a11b6510e60158e251c960e141c98439263e0c3c75582f11546068c74b443980563894725838507260c34aa08dfc81ab00446d98e7700ae00ac71285b5071a39943ba882d1bfa03c40718dd70086009404984d280bb0cdc21c805d04a600ac7128e4b1c764bec006803d008237f47328db5100a1ba497f80d52a9e1d242a488391cee3a5c228931681ab38ec1c6839306320cd486188391ced01760158e25066e392c1c2838d0726382c06a82e7061e0c3498f8e6504a6192c01c83331c76017411688050dd21adc44c8ead009a39da06ace0b087200ac71283371c9610ec17882ef1d5637f498f803d1cca094c71d808d00d239dc74b845101a910ee21c833704a6382c725838d07260ccc71d831d03122a7a21cc053066e10ec746802b1c4a392c1c285b5071a16b41c98659034a0c346fe8e970c1e0bbc3028cb1087220e475682531c760cd418f8c9c8cb3014c19b843b0b6a0e340f486590d5a3a340708dea8d5b3a3403182c9269a039c6eb4659871a) (q (ReplayFast.packedGroup 6 0x6e451d400f8372032c3e480cb19de06e4065800f04fa18c43118221043a06fc1e091fb0d9e0a8400b8185042a06144ec86af1d7a0fa492940178c4618c43678017074a028410f821d003a0b9c6dc8c6d0446098447e86af09e246c425a90cf21da3de401c822f041e01542368e0c803b005c2f0801d0d5e07f44fd8962803b188c31a875123d6083c4cc81d511e1005e311863513b21abc00e8db9002d0076311863513c61d3c3dd400f819606e416a80cd0c561fac47489850d62188c31886d10c6a3af400780179c5226ba007c00f0442005c00e890d11e61aea474c8e90d6207f49e4894a91d3188c31886d10c6a3af40fe820f11d21d448f589992caa28a2474c00f0442005c00e890d0d760f9c47447eb8c56032c0c286e5842a2772315c0cb03721f22066ccef019706e406683f901960b1c1da83b70c4618c4368800f003a02dc00b80cf03d606148ec820b0fd5032e0dc80cd076a0edc1fc82c70c4618c4368800f003a02dc31586350196245c8ec40cd837218c43158623127e0334163891d24a61b9416686d113462544ad7894a934716d45ff491d837218c4311891d00520b34368491d8382033435882cd1295033648e893f03b6005c00e80cd043e08844e9491d83b624fc318862b0c4618d406589a30c6218ac37280c303e233cc92981bf123a37ba679c6df1be124fe31a86230c620f8431583df019624fc1f981b9059a1b44679895112961b7c35891e699e7268c06186df207524361de811f121a50da5fec34d297517a62f487b2956301cc9494a25ad1207a202dc7a900b5286631686d28c9319240168ea505e25102508c0090889281e35a912493e3025c26090b293db172c39c88bf24e1271e27d959c935b0d3c39c90eb0f4126861e295fc932b0d743b9498f801a00240bc4979ab5a22422acc5f70ab125de2f18a188a4700dc291496f88be4eb21a1c3432c0d073e2d881ce8d3f271c34f44d987ba1362494c5db125125a61df8e9c8e8f17a43a3422f8c9608ba350c5fb2cb1131e26386a086e755bc92442a986e60aa24adc3b92a1d1d061de874085bf0e4416f47a1874e1e824aac36d2be9073e2de81ce84670d94119472f85c61cba4a2c5150a7d24fe318862b266524ce36f91ee92230d246b043e9922224fa0dcc3e903722772488c9f109f20f9c49943e987d2085451748ef86820b64b1a41b987d200744bb88ef128a24440dc49458f82598c1dc85ed144a4e7a477c3e912ee25144e3895507be0f1c2f683b90c4618d40ff821112a225e447485f30dbe13e40ea8c6b24da1aac477495587e606124a2c97707d206e44bb8911841607fc488493393421bb44f849098a86146a477c7550f650fa600e85df12660f141f494770f7e53bc4ca43e9928a24cc4e383e911de0fac479c3e711e923be1f4894511de083c48448ef926625549398635078a18ac4e383e50ee225141f488f30c621b941f5895b11de2ff436f912b2c5a56141b4495b841e25124aac94507d623d41f4c94507d624cc1e289c713da0fa41f3958305a90fa64a2893318da25544a28933078a27b44ad89c707d60fa4318862b0dca07541a681fd12f225444b786df0e7a0d7c894495b9266271c1f18945126631b41e281d512aa256c0fe896e92ab07f44aa495b928a24cc63689ad078a27b42ef87b30d56305407f927301421cf40fe94e52b06252a4a2c9450f8627724a2c933078a25144ad9272928b24cc1e28d8d13da25144e3896907ce589a4b4c8f5128b24cc6c683c5138e177c3cb898f1d6e25dc1ef83ef13da256c4b486130bfa25144a881f711dd2516318862b0dca18d43b88a070dbe25148f74a07940e24224f6c6230c6a31b455849698c56188c007801712d213ec34d808d28ad27ae2fb8fa092d318c43118b27059a1b4a499c9eb12d207c449949eb99de25de0e087971421256e3df89ea927f24fc4ad821512ed24fe0ff81fd13d9247648e86df127d33be64a89dc99b306a42b74cbf8bbe4cc265ecc95135d23ce1a8834911e526e61a689b8935b0d341a489ac992b082449944e989d20dea5ffc01d26412ff63b288f2966714049984a7f8ba21cdc2bd966694931d642ed920c947f04f42aa4a33a40620a2505c5ed141528b62fd83a705b206f43104a298e72255250cc4fd247d28561d7918e938712242a1499993861ce44cc4a1187c20ee49294a0d941a06540cf81a11de128365068f2903263bca506c19d0322411a501ca03141a061c0c89042941b280c77981811dfd281e0fb8978940706540cf818b1ddd27fe0ce818720e927e646988d710421f84aec837507d923f64ec820f11f9272e2ee948492ff04f494c494593961da451449178fd607c44bf86b112951fae4a286b1122d1b8e3f586e28043003c01085db0bc204e24f5c00f003a51dca7780ba93cf13ec30649e189f618524e9d611057d271e0df8797078a494a486c00f003a02dca0b80ba91e323c439c890c931f06fc4c749c393861cf4524499f86fa0cca4ccc7371371263e1ee83b724a526263a5942a930719e49fc497d92fa444c3be912292fb1dfc3c291c892db13e4566495f959a13b4560495389f22f5a4a7d3ad1e6d250e009800901710f4e0a583450ece0f4c916493d824e54aa188c2db06b20c4249bc5d1107924b625985a30a4d229e1f392d6914b47ec16a48a387ce) (ReplayFast.packedGroup 6 0x12cc2e7820f127b24f4480491f8bc20f04836800f23e9239e1d285d5123d07be0f7896b03de239c5ff8cbf130243144a34a49879e248e2028401124524e63b195b5293d248e3b1949f0bee56d248fc3ff080613c435794b1225d239e47385db266233d2473ca490ab60e940f78bff19e6341c862893911ce130ca8a946711ae0f9c49187e1123e354e1a493049a0f18ac4894cf38ab607bc68390c512ea33cc4b84d07927624e4679c57b13452ffe104855a9493083c2ad4a2f924a21ec2aa49af91a621ac25c455b97fe29244ef89af0ab607bc4c085ff1451156e5248bff13be26bc0f78d0714462954278855a935f33cc0dd83b119ea17fc6a9861514521f1451785f71b3626bc5094d9b949a363c573858f1215363e2ec83ff080a514c39b93089aa733d42ff87591452285c4d78a471a0f1f1430a4cf583de25aa679c1ef12d633be3a48934923325041688918935f0ffc20184f1135d32f62ff85e10c2529264ef81ef1491325643c886e97ff07bc27284fb0a02156c4ef8a4992d629063e185df13f5156e4ef83ff080628f45098a3712d61abc3a4930712690f3620284010ec6156a0f7c1ef079a14044f9c7bf0c29258e47b89e529ce249a1e6c3cd03de28dc4b181f71201258e2ef81fd13be312c3e182c7139a18444d285fd0dbe47fc51543cd8186269416381fd13bd07be1e68a3d03de139427d85010bf6284c0fc89f283df07bc30a49378bf206f420284030afa24dc4b14a3b880a10043b4855a83df07bc51e49d98a024e520f7c5fb079a29040f785e10f8a0fac51d89d9145528ee2fe93951452139451d41ef83de24d24ecc4010b0a25dc4ec4a41879a07e44ef49e7815a02cc034802493b306f420284030bf2161441e896390f6258a467c5dd13cd0f3651e83cd037a07f446785010c2a1f1447b85fb148227644f24a41880a100c2e8857b110627a4465939528a6178449349d9948217ec0de875913b216c492b95c711ba276c2ea8924948317ec0de8405080603fc29689e50242276449392570bb2506a467ca3d03fa0f340de8a410bba13ec51493950bde2ffc46781c7277a03fc5248c95127a14b61ff84050806174439b852c992b241c2bd8904949347ec51485b309f636e420c9427225a2922467c1bd080a100c4674bff947a07f452084fb2709233e49a85d9110620f446588dd119e3f9a520c5fb1476284c2788a369477284c4f9c1bd07fe101420185d51106219425884b30d5e02844f98eb713b928d62ea86af242528be20284030ba2220cad54a298bba4a82467c77d119d25ce5238121128124f6513812112690f3651e890112e6268c5138999120225cc1e6893d0bde28a449a8c6d253e1d644c68501146e58cc4da4a2983e625ca49ec5db12e60ffc200893d145228bc2ec85d5146a106426a8e5f1cc244dc49d85fd0a22513c21f85c3093a181251ad397143528be49e81bd080a100c41f88d524e24e5c4de8c6d03e624ea514c973127a0fac9c2493d837a13ec280893d13c71754509493d874a1014201883f11aa54f4938873113c644bc50d893d1365278e526893d138125ce4b989df1b2227760f8893493b34e5c5154973837a25cc51349d38d5e1fa24dcc1bd148625ce2fd8972935f1abc98349a387fe101439b85d12612130a4bbc9770da11a4641e869092e717444b949998bf2101420089858ec6154c4bbd28111be495a4b9c3ff080a100c39b94130b49258e202840102861552348c87b0d21165e300948c8a5f0ecc98a452b8a56165c297495198fa030c5eb43238646201a4a5c94b22ca11548c6494b88da11848a1493f897a501c96649258806101441e46d18b2e1654348c7630aa5135620c85e30242354c36893810a2a144c26a80ad010e1a4424b491d8d7a0cea48bc6fb247a4852486c34906960d1455048fd974607fc67248f58bbe1eca479c5ff0d5a07a2478c3a107d923a62e59461299d228e1e2953e90b345fc2a89092905b012c215481f804a04c409b80ab103d1ff61e081d6801f003c3fe4087801e021a33ec00f0cf91fae00788a28f77003c4164659801e19623a4c00f10b1004600780108e87003c3a44741801e1d0a38dc00f0e81168600785a08d73003c35c46ad801e1ab2345c00f0d150bde00782f68cdf003c337466b801e19aa389c00f2a8505b6007816c8c0b003c3024573801e15ca26ac00f09a9134e00784d28877003c21d4637801e18da1c1c00f070504ee007813a8677003c19d4025801e0092372d3eb0f5d1b464bb85b92b8d1b3e2d381e88d77140430a463587b2486a318c5b10a8918ae2f093948c47586c95e831287d317fcb2a871b0eb108be38e8713296508861df8754837309b4ad04017a9da3e248d7846d1ec9003e00782d30dca005a010c5cb28ea51b200bca2f002e003c01089dd192a23d4066c5e126621c849e44021804231b46774021801e06e44ee8c950bc2088c01086230c6a1d4411085e1044608bc0668610845f178411187210c1e033606685b12721088e2fe80cb2729088610f81fd12e5087e26188cb23fa535210ed44324ad032e39086108043188c31a81b90ea2003c00e8999019617742f080212bc6325465e892513c6276408380a51f2503364f189b9074a033200ec5db003903364f18d611481032e2ff94a513f500762ff94a52ca9003e51a800f002f)))) (q (q (ReplayFast.packedGroup 6 0x22043e18947149e1d2448244779102265c3e180cb0a3a104c0f7890b140a293c2c58973137211da485c0cb11ef15ec1bbc69106ee248a440c4e50c2921464cb80cb07fe101420093b7076e03fc383852710de21e42eb8553037a1da44ac483d927625cc52745d7880a100c2fb8882879b10142008cf28197104c0f783ff079a032c2eb88f7076e20f45028a431b2236e44838dc1137a0d3c4288a4f0e7251cc4e8926f0f8a2934166868d135a2642428ceb70f862c9c428915c907b032c47b883d079a175c0f7890b140222044b8490b83de36446dc890b06f6160420284010ec637142a983db10f223ac4ab88bb069e5462485ceb703de0ffc48287c3164e21448ae858106f524165078881130123de41e83cd082607bc495893b122622061ed8dc4907b0f3467780cb879a104c06581ef080a10044eb89e513d2249c2c085f70ec6154c43c88bb107a25746dc89b111020f1c1ea869f138a27d4a33873911ee230e1a787929103032c20989e903de37144eb483d8826032c4f485f7080a10040f789d70b02261241ac5d51209175e20985f70bf611de49d874912e90f3606589df079a21242eb81bb080222042c0869108ee25dc4b2447783de21241e6883d106a11da440c1ef10920f3441e85d713ee20d4507483d8bee06ec20284030bb21a4441e858111ba242a41ac3cd10921d8c2fb81bb03de101420087c31c6a598c46187311282312c1bd85810aa6220443c8835117626d4523897b13aa22241e989c0936b1a343c74941928216042c288fa928310044bb896a88ef21240dd81ef0802283c4c0858112ee1a421e6c849037659f409e83cd0bb217fc23b45d78376175c42488c3918607bc20284030bee1a441e6883d0b0204f446e967d1217495c4b048c38826032c0f789d713d2160434843cd880a100c2fb887d07991a462028401080617dc348485f8bee2412424c4131455210e2e7870d89661c3429347958bfa1f1427f86128a5b0ffc20284030baa250225ac5dd09fe183a23bc94d1479104e2fe81ef07fe1004424890b0bc2184430784e5132e4edc3a4894d0f8a03fc1bd84131446287c4b281bd0bf61a342968a171b7236444d988ff069e1ce42c9879508ee210c46144139d6e02843e283b70e9213941ff8405080628f42ea84b310ca104c508897a8827100c1ff85d5096621ac434885f03de0dec2028401096a104c34684770bf627324cbc0cb13bd263605084b292e7162c6c7494d8bbe1f0c30849418d5e476a424c8491217277406589df12d62b9c49a8203120121262fe85dd0c1e2124065890b13be177430786110e9228248fd80cb07fe25744a687c31d6e0edc4c084cd09a227343589154921717f42ee86110c1e032c2fd89df037a06fc0f7803f0bba17f43e18eb7276e130407f85c30a2228f42968a26920b10142008a2e909313fc51b40cb8196082449a40cb8196284c6cd89051a0e47ec51e8c1501fe2124a0c890a9093162c1ff83cf131a26d41d0834d0e7a0fb4424852a920b242c51389051b361a3437783eb29ce1f24a7f8dbd13e5242e1078900920b24146cd89411a0e1e7406581ef079e3714485897309fe285c50d8325115e47e432d889e92e70fac3e48973148d242e2f09395145524166cd89411a0e032c10788ff1216241427f83cf272e37144834973a9fe29324a0c1c71b96250452a8c151b9a265c4b98a349b9b0d441a6890b18da27024cbcd9b0b16372c8fd8941132e295460a80ff07420f3c1ff820f07da242c4238c6d021a270439e852a928325043df85e109fe366c1e78dc5272a293a4a0c4ff0bc2366c30985fd1dca25045274dcb9b36032c50f8a23079e371450d8dc78bfa33d2683c58b134528262ee8e070c1d27ce1ff8401238e46149f0915c9283160452448e78bfa4eca430c605004a108c29f483f807e170a23cc86108f113a622184450c36002421440cb9a0e13a40f783cf107e032c5048dc5272e2932065c83f13e6032a41fc0cb107e17fc67a8dc6907f20fc274897b11ce07cc4a048e7907e13a44bd80cb1a0e539c4734dc789d2032c68382091282539c51a483f81961efc0fe820912261c64a5940cb819620fc6e3820f11d5371e0fc890091cf07e4485483f8196341c473929f107e28f26e2c581124520fe4b585d5080a100c0de85fb107e2354a75898c91cf082447389129b8316042c989069b7b16045154dab8ada369e3408316819713a451b85ff1a0e176c06587589a0f341c51347eb878241b405591f501621faa67ac5df19e9341e68384e91b4e36ac3df8a369b57341c4d18a3c9b4f128c0f783ff080245748c28427084a0024a164da387fe1014a36873f2611341e6838a269b3707bc4fe4d0783de162c4fe4cf58f7e1842679c925252111e61ff840100f611e265fc61d094128d6107890a942306f42fd8882927b50c429344e9942206f42fd8a35147a13a42eb85cf03f2239c49e8c1489d328440de85fb146a28f41ff84050806220c43284e90966028493988e689d328440ed81ef09d128d6202840314692ffe020806901192846104893512d61bbc25181ef0a0a43124e6c5930b1623ac0ea8970934b284421348e783e624d22add39526e618520f7c1ef0a0228dc67a81ef09f613942ad83ff0806284c10488e7126a28f434f9273182a0f941f380a1139a2694abf88dd10ce) (ReplayFast.packedGroup 6 0xf8430081ef21750ffe0e980ad01661a2c42841bba48e23ba095c935037604ac20181bb07fe04ac51e81ff09aa0a1c10a84b886ef133423c428d878a12cc14683771415175e0b085d68cb302042ebd273016702b405980248af3193c32689a08a5b07541be951482570ffc0dd852d025616444878d9113ea0c9445785111b724dd49c98201130104aea73812a8233046460a452d8a5a16442bf94e7120d14b62bf8a4e8a4f011c99e44d58b1225c225cc58913c9100e2bf840287ff06ec1ff857f1455101627e84d48807162452143ff825617cc2e5840508060ffc0ea832506fa0e7439895150f46232c44181bd12d50ffe0dd8589025608544f28ae703fe25c2095c1bb0b22240208cc6010a22046409583ff1d6a05b4012843f0b2d0ffe30085110bce06fc0f3920b0fca05b41c693fa842709b431a41bb837624d423b82131456084448085f303fe12e4573951506fa075410a85cb07fe100c4f2883d136250dca0c80a10a4e19644ed452789de276a25cc5cb07fe100c10a895d1b2225c441e8957283250dc4b280a1110110062f39208842706ec515840108ee24d41098a3d050e07fc10888ea8427100423b821313bd12ce025931f29822682109c213120110062008477126a06ec51585f3096603fc09084b90a4e2b9c4ef452787fe10144c089710b8e149c08688910c0e13bc2bc44b98966048407f85f3037a210c51344b3982a28f2200c21508ed0dde26b89a0850f180485d83e124e630540f7c00f03d1076614394ea837724d42eb837703b207bc0dd94e70d9d06ee0658a1d0a5a17b406583ff080636449db927d148a03fc20080a110ea06ec43584f109722944355885e8803032c1ff840501fe04842938a4483df0ddc50985d706ee17c40ec83ff080613bc2e49273014219620ecc4010d2220d40ec85f113c60ffc201821513b613bc30384bb1122261c43383c1168212ca0ecc8350d2210044f180cb143a032c4f781ef148a179c0ec88650d6a4a7c4c9486587fe100c4d7962a83b3032c05080a703b20f044c94835819628c4348840113c6284c2f8968101420ffc20188808d2310044f183ff080603fc090811f106a1a4405084770be2219450b888189de1962432c4770be2278c1ff84050a4e04344488da30c0e13bc4d94835823e048406588350242047c43280ff13c6220410a89e4910317c41ff84050a4e043444884ef0c0d1a4608f812108021a44432ca17107a26ca348c11f0242032c348883591022912348d27d0b4e04842f884ef0d2207fc1b889708d23032c1f081e9027a069c41a96571d0a1c84283440181960ffc20284011446294c27785f10b92219407f81211496149c0dd886f0142029c43c899b0aaa0f0409e821503fe075c4fa8691130121960658a5310ca5a0410a89f490cb032c52985c90be213bc1ff84050802100c05084b310ca21e42aa813d042a07fc4fa841313011b3e06586cf148a173c50e4881907a26fa434c68b0825217e3e094b28d9f171c2e48a1686ef175c3678a3d10be172c1bb485f8196294c0659419137e20f45228d910a592146a6181e490930f9c33581e4907b17446d146cf8bae1b3c41e484387fe101420185c712791b3e6c885eb2466305407f884306ee248c4cc85c707aa0f64367484381960ffc2008a45137e1cf447b86d1192a14aa41ec0cb0a5a175c0bf8a4912c6171c47b46cf939e25c417b89a88baf175c48046598cb2181a348c3e10d9d196644a84b28baf084423b45d38ec6230a2bcc96512ba598c27c897a8a5b29244f744b1876e0f8432c4479878a17b43738a0b009609fc216865713410666356819888ef032c518441387c21b3c9db43cd82a2181a0f7c0cb134627ba0ddc3ff080a100c42140cb932e032c1ff8405109217dc20981bb0ba6175c437847703de15e442f83cd0a4e149409e876901fe041c398967d12b2259c4ab41ef8bee249443d8997019607bc4b0967d027a217c51d857d1392519c47d447783de076c1bd84131092032c2e981bb0af21a42209c9350962177441e88490bee104c23b8997019607bc1ff84050e924edc07f852d12c215e4428852711d611e443a452d932e12c42ee93b701fe20f442480cb03de0ffc20281bd0bae21bc293857913f912c641e88490bee104c23b8997019607bc4408905096227dc49785790bc21d244288965126e23fa258c83d109217dc4cb80cb03de0ffc202852d037a12c4432886910f221cc48585e10e924edc4b080ff0af2149a485c997019607bc20284011256244c2bc8a3f2cf912c623b899707fe100c25884b30d5e242a296c83d109217dc23b899707fe100c2eb852d10ca12c4259890b8d6a028475b8918920b265c1ff84031446251c75b87490142260425981bd0bae2192440c849082611dc06581ef0bbe22042bc898a9103265c71a8731164e1aac2fb80cb07fe101420084030a4a21bc43a88790bae21ac2aa81bd096204f4b3e8964907b032c2e885cf082611dc4cb851d03de0ffc51e8a13126a0ee471a8bc3051a4542209c9970196104c0f787c31102241441e8a04920b22044cb87c3019607bc482892b128e15e42e88376920b032c2e988f69103265c3a489051102032c28e841303de28144ba858b1371241606588810ba223da440c9970f86104c0f78905149d11de4cb80cb082607bc23b85d30ba2)) (q (ReplayFast.packedGroup 6 0x55b421c944d24fa5a042d682f89323522cb2b498b881a2b3242dc0ab013e16ac3fe41cb842a072c9b146cb80de0092263d1670add072ea8b80c12a2a0e1c4c3852d2a46180410a8603039656241b291fb098e0cfc10a85f30d9617cc3b294cf11be238c3ee887710b64e1c47487930b1234ba42dcca1194a13bca7b41cb856e180c16781ca8d9733746708c9319d213bc42d41cba3f61f3c26387530d96262c9c381ca931731246738cdd0df233a2365cca1195232ac37c8c42898f07042f692732966363426386cb28c50ade1e082b6930f0b34499497b8eca4cfca6749338416225610a8b368653459c9d9429f9182007c3e18d750032082c5ab401991820b4c00f829f1b1a23042f68d45112a36449198329003224cc4b5945a9267007c14f8dfe803336441dc87070032061214fc8c1058e2254460897b06ba0f7400f85ed24fa549c9198933053e1f043e18c150222364419481bf07721e5c4c380b3004a025404b89190736146c16b85c30bde262c0de81ff1b0e334c6448c39074e18824c5cbe516f22e2c5ed95b31791261e03f815f048a0ccc19c826900bf0b8c02f497b9266007c46087c10f8617b444a92331b220ca4163897a930b4e7c04a839b13030c0c18089a10c3e28624bdc0191b0e334c6448be3187228b468440198be607fc5f2964517b613e400c4933859a230244ac89511ef0b4c4604895803e230444a8329077249bc16380d311ee07dc56448f78ee62f9443289331715225600f88c106521f0c44a8ad503ee2f8a440c015001204da194c8c1058e23dc19488c10e92007c2f683e1276e220493e82bd01a626040098093015a559c28381a512f5260600f88c12a4e23dc1f083b908361a2ca4b8024853f51e414f89a092f7406c06e8f5e92eb2b446ba4971a04a244e06e8f6a91ef23043a488f68653007c2f688c124fa4edc1f081bf07721e5cb3187c11472295c45195d307fa02549d8839b06524b22440c8811ae9230646089131a41251ea4e8fe0918325d400f8947118225944b882d4918323044bacd2104122d5a460c01f128e47ec93980ab1a42083cac18dff182a17fc0e085df0f2e1ea456488c10222128497985c329ce146a4b9c24306be58524b8c7bf279125ae5e1861492cf13ec20c849092cb0f9c34f4963a50e25524b0c007102d257605880248517029c359828a92af1ca407c851a92571d9467149258eca342a47dc1ff04162bc2205c5f3081522ae1f3827107821ec420d88490cd61a2cabc920a8837054c0888a24803f007c6bc42958c3e48a20e3c5dd0c1213ec41f401f803e0b1c492401f852a007c49281c71156106c47d48ab852a22ac47dc1f117a522ae00f81c7052a17fc4558d7714520af447d88b3185522ae1668924838f0a54492895d038e0b440f8892a838f007c49287c5052a071c45583e105a25954a8d80bd125e255c3a98fde92bb24944ae8c8b1ace20ec1668c3a92bb0a541d882bd2686355a14ac925058e0a5248bc6df122d0a5600f892512ba2d5c00f88ab124a3644636875318da36444ab80d1052a40fc3e280d3057a40da4aec74916ad249669082091a4222ac00f895d124a2d5c1e78c6d23f625841648d7692c3330cb198c2a924b244c49280cd16ad2496a3389611ace2d3467d8c6d0fd60f2465d89251b2d2586a338d7716ae34043578c6d0792365c661495d9a420824690801f11562d5c4898c6d079e17fca33895d12c217446b6496192ae52ec41a8349193525760ea91f912b30df4a2649578e721cdc665401f928e0fac163801e928f35d410a8d208f630f043d84935876e24d200fcd21003e35d249bc3ad11874e2445a401f84162d5c0ff88ab1b22230c00f8b8b16f22f6c1d7826d28ba24ac469927f1042028445a82d317c9007e46188ab003e17ac93f81d328324edc05681110d1602cc9d88063126e0d740da401f876e364400f8935a44a24d4a8e401f928e308c277801e928f0ebc4a386b5107632047478c50928f357c25c8cfa803f30cc60185f3003d25061b39656927b02cc93f493b89de1abc37648c3a3f60b4446185070f8e034c15e91b690d302ac4344937998623a4680490589ee52e214ac90517a50a3e1478295073524d62d3938a925f24bc05380a5160524be61180a3169924ae5c58bc910762de2493c11f0361249635786b11845248e08e80b12d0122ae4558ac892331e6496947eb8bc21faa489c1fd17a523ee27b8d3e9157083c47d40cb819622aa3ebc0cb0fad18660658618913b032c44e47d381961f4a003c0cb000d1f5606587d4920f030409e933685e70b6c17948fb959223ec483490f8d5e55c2483c20316ad1be636f86af09e2481c37c836f06d6483a47dc8fb120d242e243853c920f07dc5e94905818631e2480d1ed21564b0247dc8fb11ed23fe1de866491f71d2469048f79aea084456448f38cd65722475d36b0edd230e27c84ef1acd22560ff8883842229f2440c4f91aed21963b28baa90bf0b6cae7485181a644aa421c349226520f639b9494906b1ce45fe47e5880e590426c46cf8bfe33d2348c3e7114e07a40a9866a8ccb178445691f500860f94479809325ad13ce60a800f24e513562f68a388973517492d94ce896713ccaaa4477a4061e8220dc5dd09fe1992201c41b2a3d04ae32d84248197032c10584768197032c0958a3083df) (q (ReplayFast.packedGroup 6 0x4cbc2f0821f272a2302483c1fd14f50dbe1e7949f11ba480c26194eb15190db65598acb19a62b3465d836f06da0f9c54c436f99760f2c193836d07ca2ab21b6c5ff25ae07a448f8cca864f0d24abf88e50fc2238441388df10661d94982836f06da5684483832691b3527c46c8ab499c7495c3b1858111be1f744da4cd3959632ec5668ab31582334c54583a5225e234c3ef88210fe61abc5f98a99114e13c406086fd0d12029cad389f901d6089419f8077056a09a2669cacf19a62aca550c4f11541334e16a8965199708245304cc38e6e490a65dcab303fa29e265bc5cf10e12ae655c81fd15052ff63008bfc9957175435786f901b251a2654c5db0a8132961c08277273d0a961528844956b15ecafc4aab964e0a7475b4aa19f421654a344a7594ea19945554a97a28e466c2358f5a929f58dca41894e94bb297455a810715412a5654a8a9699431b7c54c4c9b8ece27b23dac7630f6932563e0933899274bdc1554c8b828a1da4920435786ae55ca644c355281d32065be84b716ed31e613b8a9292ab25543ec4c51aa522682621d3552c0a04da4d8c731136130ee19f876313d930e68fe952e96172e8cab4888e940f213c5034ac5909e54bc5854a6daa4e4d5460a4a07aa5e2e02290c4bb14d907ee16381fa897713bc9af8211158a180461c86030a0e072c5668215014e082c2f986b3156629842588287158e1b545678fc70976281c0f7852120b130e60e58a8a958b4d7c30081fb2a46072c10883e7241630e44518ac49873180c16592e29793084453c4afd96fa1ad45f54ad9848609a2549c3e326292a460538afc94ef0e941d18af683f707ec536c211158126660ff821114ed07ee0fd840984222a620fdcc3926ca07ec10884092176030414381cb13321034470882703721be4549499995ba20ec54844098be6084461c81cb14da1024431c60315b1081e2e4887710c653ea0fdcc3903f617cc0e58c3b0812082c53441fb840e07ec4cc9523179110262768408979317245ad8b2909da2f224ccc5c915ea13b420685f3133129b60ff8a6c9877082c52d4c3985a64d92619c20b14d52b165458acf0db62b123dac5f30dba1ed2615c6b328892c161ec8b0497ff029ca1446a78d4e128257cc6af0d662dfa4e3c0a5014e2be24bdc0a5014e2c02353c6a70735243e1ea897a860f175448742fd860e0bf2493c363124d25ce1f18972856f0d9415b45d782ae175a297c3dd0a5d15f620c89c689bb15f426e464788fe2ffa291c6470a45073e2dd81ce93f30e844fc46c787861b1c3d94c23813e0092600cce929d63002601c103194907662f994eb03b212ec46587852bb52ff60b681e897cb0e8498241d9874a07625f1c16d03cd2f262c8840a97571b7c6924a9586922a5213cc49f04f1282e11b8049008a282a1d4d353075205ea5c5c6790ad52de66ca91c296830f7473d4b25808210b2338c5790d350c8e33883229607178c210853e95ab4dd4a924a4d949a15c2562d4cf15592aa61ee8918953f1cf45f04a7d8c0a06da52ac43d0cee15c2529c5a72785294630f9264949f52bcb374a4d8a2e1dc2523c5111492291c0464a4b8d024f4a524c041007a14fa523c06500d25232397c5170e5d29162778cb694874aa48b383388e5f1dac3974a3f867a150251ed3a3128628f242dc5710a2e497a157c39b10b60abc2b74a3dac1a05ca51dc1b704fe124a51bd4510ad528d630d93ec946316f442d4a2f83864aca516c5cb0b922b12515c0c314f1216e2dd9617073509ce139885a87530eac1d48b3e944f11d42348f38944b13d468749898bca2622502ca05176d288e33b93d2943f1a0433b8494943b046cae349c98e9a272250dc5110ad601cc9d94a198cf215c2376c4f90dd9285e1a48d049427171c5aa4a1189de2d22507c5cb0b9a2cfa502c0c318b528060ae86011b564e4a4fec4f509f2350a4fbd523164927d602092e093e7010402581ae887310e4057802493df186c21649e980d64a8a4eec0c318ed1afe35f87f91341276e04d84a0921b277448689da93cb09a48f2849293c731241a28c4293bb24344ee49df82e205a401249dd86a20d3454f49db95520d3c64949d7a70e32ac39b8ca493a3274445749d58b5250ba200d52526ea10024e8d4ab0649273e30d8677085a124a21cc4390049273639b8528937f13e42778d5a85fb00ac17e494b815626fa37fc94b0dfd2726210966e887310e498649c58dbe356a4e0c4f509de34da4dfc0b102d923560b088d492bb02ac4ae49bd82c215b403481ae9373128431686250ee126ce2778ac0936336344d086c70f9d26be1c4956f0871059e30083e7241607a40b3866a935b13bc68a49a98b122ee24d1c5c70b922f1a4cdc603273112de2c484b691ab055c01244b789da172439b86af2606234446988d510e621ac43b86070b3e167425b94f91d3126662c886dc83970b340e549978e7a264ea678765068a50fa4c8c157022206c24c3c0ab004a058403f81ac8ffb00940438d4e8397072c0e8c1ff042a2eda0e5c1c10c02548c4c383c123f6072c1f38271241607a406384f302da02c4ab681d10ffa01242d682a107360b14a3e8300903f167402e41cb930e072c300828707c207a40b390bb15ce180c40f89931321207e1f0956f0782033ca26800b103e5a024c9c60107c207a40b3956f0382) (ReplayFast.packedGroup 6 0x1a142b844098dba213a0fdc21503f61024622866f04162714588466f95f6316427785c90cde072c460857f081631241ac855704162c32337c20b0cde2c3257dc20b15f5284eb108a1295f75064588440983f61022568c57f081524d631395ee92471b7c10941fb83f624d410a82cd194509ce49182730d164ec236bc5f115f62c84591857f09f21b5a49acce719de24d460049418e5a0b9249ac1fb15a20f840e08603076e25043e38797182a17b4a93927319e624d44c24cf387c22b441db841b015a02cc3459496980307ec6004cef85a6339a674c3d90e012fde05280a317ed339e0fd8cb3842a328a58ec737163930061058b1a95a307ec1088aa494d34d54440956694c71cacb3c41998332297eaad93b094270264012492b84162a5243bc20b16a91d5e3b1892a83f707ec10a820b0eae27141f0951b15ce0a7c1b18a5f0f8221dc3a5953304b6489a43bd52f11c621dc2f88a95156a284c3034a5f87c2546c3019592938b0f8491985a728dd1d5e59b8c6b283249641de81d50be60f6433781cb11824ab44d687630ead19be08f90bf0b4e48946359419077a07543379436936703a40708f83274a4102337c5f324b226b4430951711824ab4303888f112247f4901884f0b23300466e41fb84160854108936303f617cc33789b30a42297c53285c909de54bc2c886dc936717ccb318a690dda103427c86ab11c6574443b94f714c519be1f086031b720a1c56895df00321f044b680d30cde141c8cf89c50b9226ca337cdb90cde32cc5568ac70b8e102a669c731299528b61a594cc83f74d8c1d98211145a07ec5f18a60945b007c5308db915a2334c51689b38be654bc47188771366181a669cdb9003e0f642f590bf01fe2b1c3808ace99872f8c0fd4cb387c20d54955950c991710345ad4be38bd64edc0f781d695bb0d2453f47b58afe1ed2569c5f30dbe1acca884ac1a3f62fe22c8c5910afe2992492c76312492ae62f88ac8956b2d5c2bb8b54955f13e463e4a7f8ece29fa54dc57f11812a5627c8b5a951b173450948c5877e1d2caf0888890c31cac9a5479384162d722abc11f286e42fc05880ab0b4e1a2c0f395e703590bd639c8793117622f443c92030aad0a0616c83a7108e0a0441582f4908b0f4c46283788ff7178c4304281908a211c3fd920305012a1e0aa96049503289c54040fd86fe03f2542cf2d03224122513ca85144e2a5a542c46308de11c479e4a839eb64f8c22e8f48950359447ac4a7b809610a2535c8cd22611ef6535887f0f79247e0bf891e82630024098487d8a1e21f4acb4a75836a0c140d74a6b8bee322a52dc6b91829267e1bf899e94570b8408a94a29417162c68842a5874e0a945f249d38c022f8a4e6c3db196d26362c2884c92eb1b7c63d491f8b0a25d2483c3c50bda53d45054801ab2e20046c448d79402545a426c763287e54ba41ad521279d1bfe415884717c91bde1e786f68227044c09180248a4f17b491994e72966516c6c6436d95960db456086ff05a2149c3f58acf05962a6441d8a8a8dff2b0429386ff0fd61d24a918acf159a1abc53087e9014a232c4698aad07aa1d948fe886b0f72167c18346ff95821b3c29386ff0f8a53fc2f082cb13b203441bd89010fc640342088ac68dff1bfc36747eb8bfa253237fcac10a4e1fac3e18acd159e0b1c37f47eb8bfa419a3f1ca2b15311c462fb876329be4a0ca2e46cf94c207c453c452785a6149c56045a387b61c02293cacd0d9e149c567801f19562a6453083b113a6232c46991fd104217dc3b187b906ea0a2c1608a8a8a4f1b3c2938acf1b721d242d183ab15491b4e39c83ab043918a62fb87631966537a293c6cf0a4e007c36986292cfa04f42fb8763159e29844e988cb10f2537c56346d395a629a49738add0bee143c2bd87370ec63f9cb3e88cb027a1f8a314c6d30b9e18a435787370f3e232c8fe92572a5e0b1c5374629950607c45354527a77a03fc3a486cf003e18a456786ff0586149a37fccab153118a65408ad315ba0f6c2e786288da729ec0f88a628d9f0b3471a8b270caa1f0c75d86d30c5a1dbc16386ce8db71d8c8de46138bbe1f0c30945a38b4644ba367c0d3159a3284a0591ee8b47232c8fe8a7924ae2b22293cacf159229e42ea83db24ae0dbc46e8a8d021a330a261c50f13990db61b68ab286df1b6ca4f436d86da2b2c56084c30b460dbc29388c1272e1c84a7f4527879e527c46e920329d60b3c1048a5a8987168c1b785271b720e941e784c31196235c8fe87e1293e2304a91890d07d9130e2ea927115490dbe66585a30a4e0f3c2f081db06de2304a9190c50a021b3c1e091f501fe2aec563858b09851b3e2f086ce8987175439b84c3119623448fe88730a5614a4208859d257229d2367c3a50bfe1b3c42688a7018e1c6c486924d120d1b3e3678a8d10762a6a367c5d50e6e52ec54a834910762a1a1b7c3cf074a087ca4f836f11ca0f043f587e10cca2a6c6a98aae8b472b3c3678527a65e168c6dc83cf0a4e2ae42ea88351569149e3df9477078a49cca598d8d29fe574c29386150a02557c388837b088a1bfa483c5d529d649c454245a3a65e241c2e783cf19a62ae439b84c311a2234c439886b123e1394280837b0b161044295852501fe168c4c692c099a71efc60a8d8d01fe1cc4a658dc711812ad60fe8a70923f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2e38071182a49cc1e280ff022202b4059868b11ca00643008ae72a2e548c037839f0b121cf416a8823113615d4087850d144a0f34294439f841a239400c9515078e545c0e99273015a1a2c60a8111016621dc0fd839f00de50442b8833f0eb6301cb1748e5982a03fc43b81fb0b8e2394479966311de1e9455748f38b8e1cf4a6583d918b523be2bb88478be6171c42348e58aee21dc0fd88c58be6240a43bc1d301fa054c479868a81fb0f9c42481e90222106c2d880fc908f0544303479387ce07043cb8c150bda0bdc1e280ff273e14a413b873107361bfe6c689a10e2e260236ec0ff00b914961ec8d5d2be651b20a8c15117650d06136839f06821bfc5f288ef108e1cc49438c5086f30d7c935420d90ee082c10694b7042a0de459b8ae7156a007c14f8b4d09de0ee436e4379918a085410694b700e22cdc5a483792a3a0d740ad852486f307ec3c985770a9207ec05e877316020de456287630f8223747f08ec9138e2c1454848c5842a0b1c59b48c38afe230a3d2c3d910e11b06b2e8b36841b2a34105820c896f13e4360420d90ee01c41068ae7156a12dc3d2951d06ba056c16585248f4b598c03887a48f272b1446e920328da1e4a3d2cb1b165223a45ae44b7841a2b9c25b829f003e2d941dc84f90dbb1c1c2058b2c896f083425b815b06ba5474038863d858e14963959621027206c225bc20d058e0de62f8892b0dba2b12106c20d11820de42c4951506fa548c038840912a612dc1d4c8e9075112de411873113250de610688c12c2612da106c071081217cc2bb850f11ca0834912951d02b6169c2d9837907520084a36873f00ba139446880ff10e6149420784db012602dc01d8c3b0359102610a8b168753085459f4379841a0f940ad85770be61b144b484e5118908362bb840912a61394427876911ba237c90192810fba18f409e83a903f651b41bc8b15041a2cfa1bcc6c512d20df44118731068a0de21d4c4e500e20f9c4b486ab0d8a0ea43d2879291cb15dc2f9892b118b181c44791fd0ec658bc59b48c3868a326a42fce6711c2209c0dc8c289097399c6bf46c38e7a0d1442642998aee0a62106c8dd11ca480c3f0946d041a2cc41a08be4897315dc01044b7966e07ec1e784b71096239225bcc8b162101c603884b726c901c603885c90b8e17342e585c505ce180c91981ff09722b840fd8aeb15ee2bbcae8896f0d561bb457a44b980e2171491985c90b9a2d2436182c700e21714919821509711b0e03885c524662a3225cc603118a283a038c07109724d922c8c6071122480c2058590841b2c241068c10881317c42048952897312e417386c3059207ea361c0710d8631aca0c8db903fe230c2f9885f042a26b24b4c1e919de33ea4a9c21526911b0e03882e70d8607ec16484b980e20b5403886030f9e12e491994190b4e254c1f39515244a26fc2838773237a08543ab4953897236e4635807103fe17cc461895310bd230e10a89a890bf08545e08b6f12f22ee225cc0710d8612e425dc35910bd12e603886c307ce54543b988c10c061f3c54d876323ad01c603884b785ce0b1c5a0407187660b9c1b18071096e07ecabd82cb133512de25c811f2d020284a0c8db900e20ecc0ff82e7058e2b8416984b71076230c5e644b796fa2ddc25b8b7289730b4c0ff82e7058e12e42bf8ae1161a59ca038c36305ce180c0388c6b097607ecae69656897701c46dc81ff18d648d417382c715c212e458682d317d501c61738d4f15be0ecc0ff8cf300e21f04b318a210e0e082c25d8aea80e307fcb39807112d215fc47d8989192525a664989691641324e1058aee80e307fcb3985f305ce162403888fb0a1e0b1c570826d1aa60c643b183d91cce1b7c37088df11c24a044138c931c3d354e2c48b2080e30b9c16380709643082c27c8b2095bf0b9c56f8d4f858e07ea56fc1ff04162b7a6a1d2832b2d25e61d789790c0d22fe45f964c9a7f34fca7b424d849a0cd269fd6650df934de1de83651a6e00aca074d3786ca0ef416d888514a65604a8580249a17022c0d64bff97fe4d445b94d09808e52aa63cc2db2b02044c529c1c518f11056a488a5308292876a1b94192c16574c0be46db8ee61b6a441c5210afe220a4b7d66311891c6e28a8a1c8477015495b823a853717ac14d871a929f58dc4a7948312de5522683c50914a5340622d917a99f707940f49379291133bea44804714a53206843855122dd2f4e127830e97931a4c34b833a949b29342b64ba58a224a5a5a0c1fb26bd2c362f884f90dba5532569c3b31681281e8fe8a06897301c40fd81ff17a501c65868ae103f601c416984b889771724b248ae509de102a25cc1ff039612ec10584b88977128c25d8d9118d6072c1d98bd9107632023edc699092912e656f8af507b22b4a038c1ff161a2b840fd8071179108963ed8e8880e3072c1b183b319de2dcc105826d15d631ac6c8811f286e2f3c0388bc7014251744698821050a089425c940f174933bea0c8cee99e7082c57b4cef84162bb2673c58917bd2f260fd8bc8918709b44618e8898031b7c5eb4b0d83fe08545864b2188162b92586c1fb176d2bee2e685c715dd081e10388e295c307ec0ff8b86851f48cc2d6811f037e0d8c1d983dd05b60a3ca07420198b608045c349c583fe1a161058ae08cdf0d640b1876d0672) (ReplayFast.packedGroup 6 0x108c2c8873d11261f7460a811124e613d405985d708160d9c163807f0aea34141228269067219dc33845758aea26d45c0875b2991092660a80ff24e60284211811109ea161c2e38b9f172e1a342f98575081602cc69f860715c22e44355889304920d740af89a10fba0ce4398875b136918c63e391d485d3082c0ff82e88beb0b4c0e845e383fe33ca2e6c1ff2ce5169686d9153275241ea2cfc3af29d6517465c4591979a15d41638b848aeb17cc370837a8aab2f844cb8bb08a8b0d1441241d1817e0742294c1ff176d13b60ff8bb489cf1cf41a2884482a317242738b9317762efc5dc84ed02a253da292c1ff177114360ff8bc089cf17c42fa8bba89b7058c91544af8692327a211c5c909ce10442c384231122181c2cf859d0e19108e433810d125906ee0dd8422894b21cc25285a488470f24b30440986be2b621ffd1a7228e12bc7e243cd82aa28aa1a0c0bf06810ea65cf840d15c103260e280c8873b17342e48aea868301c45cc42eb817e2dd2174c0bf15d908de09c81c3280d03f60ad95ec8193178c2e1849d0ff502fe07e80c9017e08dc6c88ae7017a007c14f892f07721c1c3b9820b128d08de07e80c9118214b449940bf819202fc1f08ae7003e0a7c1dc82e8817f03f406480710c062304a8b80bf03da1444300815d0ada280403780cf046e570424e8093225a587a11bc0bf0a2218040ae856d0bc6280403780cf083213f49ee40bf8a2218040ae856d07ce02fc500806f018e08da0f6c5110c0205742b693b30d0207043cb92c309360e0cae0966f140211f40f6837d0bd1032607e80c91b22539c17591f92ba607541bf837d00e232cc1ce834102b65894ab3439d89de26b42bf8763069a27b46ae43418be2085492c857f0b210bae07e80c903aa0dfca4991f906fa04841ff40c984160322172c08b036903261728a1104160b9406485f101fa2254175834127fe1c0c5ae43418a9217943e083b91a8a1c1c38c86da85cb082c06489332cc603f42f180710682139427a8b1b16ba0e740ad922506ba16c42d982e516850e764618b28868324cc06485f105d623b4b318b5c85d70b2c0fd42e5a5d206d41728a5e819303f430180c905d6539c6c886d50f9a141c1a0839d042a303a1cec6d506820e7427791b3042a1ad469a439d842a346a1a0c4f9236608541a08c090d5e30421a0c4f923661acc27c91b3042a1ac468e42eb841603245ad8b01112a2d2435980a715420b1c58842e5836a292417540c981fa03246c8887705a9032610582e507c2032407e85e30c062a5416393d11652056ca8e835d0e564de40d881b50116099428484db0a764432172c0710d821022064c20b019108de30295c681930324038823707c20d0417282d900e2152418c82370c061f1c3b985f105d2230c3b3839d162a2da45848ec90c410d060648071058e08da172c0710dad08de1d4840881930c6407e81c100e2180c3cb80c90e6208dc1f083b906824f4417487a92c3e58fcab3815305ca4bbcb23868a85cb0f8400582e526410d0603880c90e620b1c11b42e582a605642d887fa846f10243b4884f068a15fca1f40c98f2e152418c877301fa178c0e08071019207ec11b86c107c20ee49d8876903d21eccb1085b10d7a48ec1cd82e50c4e4fe429e8419099627f417bd08d234615348bb423781921e5c18c85490ee6178c0e0813d05ee0f841dc87470f660d0411b868b0ed20f342d887ff2baa482a1e6c5e30e1206940d3853d0832132c4fe870b1ec6468c07791b9221e19248bb43418bc6002c09284230c624c82064c5e30c060f9c1a081e903ca16c406480c70c0a1514211866b29260dfc3d782c70f9d0d0609e82c705ef083420442eb909204540d8420d868a0b6448741d98a1a54ba07ec20d01fa0bdc0fd83cd05d617cc0ec8ae7003248441cf87031ae5076607e83cd05d60d041cf8c291aaa35cc0ec8d1e868303f417b8c7685d70f3410681c100e21e5c60a952724e6228c1e281110176547404a834107c20baa1a0c20d01fa0bdc1e688a3182a03fca8e81fb24e602841a043cd85ee07ec07e820d079a31dc6b983d911d220a467f88cb2a4647f4a4f80188a1b28cc46e43cd841a074c17b80fd24e602b434583cc868330a468f8c77068233fa1e6c5f3042a30a468f8c7704da598c9d88d710182486217bc0fd041a01c4b0988770be6006413b921119820bdc381839f89de355217bc0fd041a01c46b9827790ee0f9c0e08797182a17b417b83c502224e7c13b82eb87364bbc37f40fd841a0bac07e81fb073e0f3400c8ae70a190f360fd83cd09de149463743cd8aee17cc2e386070042223c61c8c7e873f083417588a32a2e00642bb951d182a03fc07e81fb11de13bc63786c319ed03f6175820d2c26006407e839f079a14a416389ac8a5315dc2f98021058e349a1cfc5770be6171c0388a450c0e223c44891fd2406527c1b5945d199103f610696130032143c2bb82eb0be6171c0388c152a4e11e43c980fd10de043409e81a510f222442aa8607085e139424889c085d70834175887715ce0e7c0fd850d80e2180c3a987cb0b121cf48ea42eb873e083443b81fb0bd6171c00c85770a1e0bac9db80ff00ba1e9463f42eb879a01c43a985770c061f2c4eb8c5b11e63b141ec952f109a0bac60587d911b90f362bb88c4873f083443b81fb03a6)) (q (ReplayFast.packedGroup 6 0x21a4b40420182a21b5c01091fb02a201c40ff820105a21642100c1ff004247ec94f879d0396007c2f885cb04022f1c2bb84b90c0e2e5c447828f140d08060ff8021253e08045c4893b05a22f7a100c0210f3a072c1b8801e82a301c459b879d0042072c00f85f10b964a7c8fd815111561494276857703fe13bc1004151804247ec94f879d0396007c29481fb135a0542103c4a70f3d080625c86070dba2c2a0a8c4b91a3d01c603881510c06080416992e2840301c401082d100e22cdc0a8c151073a054401082d11a4d05460ff821124e617b41e280a102a20804b3182cb0f82135429094b3271600643558c95110640ac4cc8a6f2a5e03841034201a6c6054660a80ff03fe008494f8c6b23f613540e592ad003205444558bb50a4a2e4c277884682a300840e58019253e135495691fb182a03fc0a881fb135a211c68f41518b8e0802038c07102a22cfc10886e1186505461088151159d0e761088ace82a317cc010929f23f6072c908801902a21b5c4df8d730aee181c447839d23fa212c648439d961a31fa0a8c021039600648fd929f242234d42868d310d7a2c3463140718422054403886e114c10cb636f840d11c21f7c37d868911be4a042bf87b509660e7457d86d106f610bc20c92f480e305441d482c700e10b5e3b1877680e30cb40389527182a49cc10882d7015a4d7c1f0840b03324c84360843b06822a641088acd0422262c47087df12da305430186df0dda1bec3558689134214ec2498d06868301bc03993b085af08440ff828b065a17b493981bf07721e5c290939f0032025434283e10736034c16b8a990c06141c1088341131623742a983d90dbe3a4c3ec8a8a865b0b0c0e5801924e602ac8fd9527182a08443428dff0332034c54c86030a0e08441a0898b11c2209c3ef832d0aa72b0c2e48552865b1b7c3768f5f0df61aac06e8689052e0fec15691070d1a0cb4077468584220d040ff8863133229bc36f85c90f690ea601082c30042072c00c9273182a04444ae86851b2211e40558c6b01fe549c1d482731bfe06640fd89bf01a601b403786c72aca1b944778ad1189d1b960109273182a04444ae827300da549c055868b18d61b6e6c8835d067220d4ac146c78c06141c4df86c70afe211c6b846c7881a1b7c4708f5f229645cc87387df08aa0a5c1fd86fb01de0cb488543a98042072c00c81ff0be6164436d949b0c0e223c8fe83a92a5e211c5c44151966e08445598c1501fe07fc010929f18d647ec0e5801902a21af4abb8d251a3e15dc5868c5a82a300840e581511769174e2e988bb117a47f441594e30f711af645580208b8f0f6460a80ff078a17b435e85251ffa171c01081cb0d8e334c00c46e1859a008236ec8ab04e20f040df82c31726047c1ac940f00562a4a36dc5c9134636445da46d785860082361c34f1319102e573840a8d830f842f583b724fe4edc4438a68897317c425c46bd83aa3ff2342d1fb0041148629081cb00411926264801e8c6331fc0618bd88beb1d8ca4e45e3ac7e557a2cec06502e9164627c84ef1799162638c901e8b0f43a486d846d1e3515d652e855518051566222870b00de07922aac101020a2ce22a9c2110682148456b83d90a42084455c8607111e47f4a0587b885170a2c0fd8a7089eb2eac62d44cf82ba06ba264c5f10e05032606487fa898715ec48144b786b231e211dc02d04750a961a682a4886f17442614423823e34da14dcdb90535102e1db8cc2880317dc676434192be0db2175c3b717c50aae5708c4685170b9c5a040fb81f62502106c4c9127d07d62f3840083a31a044e740bf8f321b92010c20d017e00840fa8b74804308340e880211b222c02124d2392b8e144c3a8420d83fe17d405f81d1004236441a08367041a0b1c342420d8b9a09b420686df07b2237c4709281104e1f7c15584b306f6022c0da813d041a09240b188fb0afe4bdc2ac4285810e4874012424984162b92113c97d01d900860ff82eb004202fc0ff8bd0804317d40ff8020844b009446a94968043089c05f80710c061d4c11287370042339c3184021817e0744124822500e21cdc5cc82270ea613e43588589004246848e480ff0daa133c9db4225844e01c43a981d10492089405f860317d62e8491a84f90e7a0d9c1638b8f04da0a2c00f8991050a4682145c3a709f2171c2f888470c0e03fc44893b7250e17ac1458bce85d330045c342858a0e074c93f80ad0ff909260ff82270b8e02fc2e685e3041659242f984b6844f17d411281d1017e01c41748c152a4e49cc07f81110492102c0ff83a70142171c673873d0be6264c682835d084613bc5e680b3015a013c3fe80190a1e2ecc3b194cb10de21d4086837523fa21e441088bd050a16642a9878f044e10da211c84700320b960b182e4881707fc27c8071017e074411282e90492305407f85c70b12211c00c85f3081653dc44791fd1cce0d9c04582c7036a058c5c04249998e13e40ff85f329ee223c8fe82c70751089605f837b03fe0744169807104921d4c27a858703a20ba405f82250e7a108a010c81f0041108e1db86030f8e1c1c8dd85550a1600842f5859d0dba47d2112c4f517422e7c3468224849307fc0e882d303a20ba460a80ff00e2241c27a85870b8e02fc12485f30c0e2244211810d17660062211c5c70b0e305407f92730142) (q (ReplayFast.packedGroup 6 0x31244f18c610e7a17dc3c8868d040228a462b40bf804205240438c8f0bee539c64184c318be03ac3e080be829359740a480870e920b9c14c8d27065b17842ff81bf29ce49cca9387bf28ee32f46c694e929650a66043814928ce1d243b185490ee60b9c19688a505310cb63e496550ea6275c8f84299810e1d2416a8c15022249cca7385e10f2e15242ff82e7037e1afc05582738942170c28d87252b0506160108d7c829359740a44159804226aa0a4c087029203aa05fc02105ce06fc2f683c529ce49cc52b8d8d29660254a908573017e0f846914149804205241698d32829300840a481592cc6348a0accc1501fe539c1e285ed27160f640ac83e10f824ec40d383fc82b300846958cb71a31052601085ed1472348a075c021010e0b9c2a481852a0e373c15887cf078a305420d960901a603ac0a4877303fe087449e81590682427c8c9854d239d01f6226807c843b49cc1e285ed037e26120a4d27302b60d7452f81b481d700840c295070562034cb0483c50836549c9398c150f9e47ec055895d04e6141c345819900da1b6c3b981ff1ef603a48da4087acba021c16980ea810f2edc0a480eb010e1e74173829901a22814196873904390cb62f0812109fe101425a85b116064e4419e87510ec6189c80f90290eee111c1bd8457202908761d5821d0baa345214ccd1f010e0a3e2e886d2829303ac1698148851700840618c7a83ff0084aba41498042317c5de83d7037a03ac04383ab0e72527c10e88dd0ba217546958d1923f24a7c20280a1181a34442c08149109903ae04381ff01d60a2c5c18d91277a08445c4428b81d607fc043828b1b224ef407f8299051e021c9de80ff1b220f6c02e8bef293e496c3d0428f851e021a14cc5a319090a3e8fd8d9107560a641968c70851703ac0ff808705aa4a7c1458c5c81d707fc04380eb051e36449de80ff073a0dc49de80ff1b22021c2fb8e6700ba237423b8b7686e34ef407f8d91010e0dc41cecce917bd0dc68fd8087277a03fc6c883ab0bee0f6459d8701178d0a3e5db80eb83fe0a3c6c8808701d60a646b840eb810e03ac9de80ff1b22030c2fc805d10bd03ae6c883ab23f603ac14c8d63065b1ce4154c5d504390a6610893bc81d718dc0278eb7015647ec9de8111023a03fc0508d91018617e41d5805d0dbe2cec8ff80eb19f20d74142428f83fe021c16a83d70bc20f0494f91f501fe0a3c3808d2c851f47ec94f828b1956345a145c5e1078247d4108c0ff00b907fe01080870f3a0ac202ec50f0af60172043d65d010e0b4c0ff420b82961da47f241ff810e36440ff85eb24fe074c9db80ad02220094105826f0422321c5c784e718aa057ca4b421187b2021c0ff820b04de17ac9db80ff24fe02848fd8d910bee0a2c5f58be104222dfa145c0c3037a0f6404381ff041609bc8fd925711ba237c47088e31066209c40183d30d4204f41458d0518820f741ae82a90fb10a2e06181b9186109be3e1896a84371da4b54420b8042021c0ff91fb0bee082c6c58be9191e30fc0618922841700840e985eb276e044493f80ad004a47ec6c882e7120e082c6468b8d19061d8c2bd873d09ce495c6718c5311be31a41ae87dd0cb20914ac3878e841700841ec85eb276e03fc93f80a123f636442fb820b17ba2f9c5bd82119cce15ec39e8871074e2374426859b12c61882105c02101860f6492b88e1104e58249c18c2c83ff021c6c881ff277a03fc1058211190e2e3c4e68c748423021c0ff820b277a03fc6c883d904222f3c65b8be0842b1b7c6bf42118186021c0ff820b1d6e02842f08d91076e0b349c582111b0a30dc6b286b31541084617387530af61cf4813420b8f8637fc29341ff8042021c2fb81ff1ad6362c5f48c8f0dbe13c41ed926d059a30f20ffc0211b22305407f81ff18e62e344e68c8283ff008460a80ff07b207fc5e58cb717b907fe60a80ff01860b3401085f703c2082c6b48923184907860108d81124630d2043c087114a078469387bf1dc907860108087114a47ec5de8d3318be30340de83db078a539c93988231a56028492b87310af6213446e8149a50e2552043c0871a4e539c60a847901fe0524a3b87bf11463634a598bb7140a0b9c2a49521279e345468f81bd0bee143c2e787631766402c25285888293008460a80ff177a34644e68d2a810f349ca739273182a03fc08880a108f217dc10883db03fe080406192170dbe238c31a880304da07840a480870156302a108cbb517722e0c105c5cf0f49021e2fb817f07b607fc10080c3242e1b7c07588e30c6a11340438803043609bc06880d31dce07848038147005e1f5a100cc59196e3172075c0c30dbe47fc07541ff9a3632dc69640eb81860f6c2fb92170dbe2384471863506f61fcc41387df1006086c13784f701d60ab437d81e100f222e40a3896083f734340ecc0c31001072e010818482a30084691407193622132010c21504160084038821114c101c603882c702a101c6010807102a2084454c81cb26ba1e7420581d9003d072e0ff828a82a34d8c010c02102a20b0c0a8802100e208041688a9500420a3c2e5879d0396007c26481fa851f0084161802105a207fc4e2879d0042072c00f85cd09f20cb2100c15100e21e7401081cb003e4a7c3d891fb04021af40fd828f01fe0a641cf85cb0f3a00840e58648851f) (ReplayFast.packedGroup 6 0xb3404042118c2227643e440818422178402e80190446084404085e100ba00642fe8b448103017400c82110c6e0f042f087b123f6075483693950bfa51dc37386bf0f2e004c02e8019037e1414250810f087e02040e884930af2168211cc021194e34cc68c8bbd19ca1754a5a4211804205ee16789aa825307f4038c02117a9017602e807102520b2c1ef951b18d631b43e3412980ba31b403882a30a9205ec11c8211283250dc1f392330846169c905934b274a04a402281590dde07fc3b987cb136646f48b68f8321a2140c325844d0e3e0ad48f1838b21dd0846010823902f6017463682e700e206f4a0c8db9084608440fe83a91a32303447e87371a8636fa108c021177a08445ee423982f601746368071058a021a0bdcc6b00bb01c4163817b051e01740388877049905ee02e82390bc201c42a4824305120a3c140817b03fa17dc1e782a906220f9c453810d0ec60474a6992c111ba4e94023920328ba2ccc2ac831507d2150c4a7873117ea36fc65643158b3e2fe2188cb6b06de2e5a154cba128ce12bc6b0428180e208e402e896529ce30543df80ff0d760a02147c05d19450a2603882c504850a060fe8b9717362e541e784110b9e2362121c05d0472178414087c913f6090a140c23900e201744b28243849a328a086c5ff0d21017e0d2833280bb0a0403882c90ec608e42a4805d0ee6017c3ce87c90bc21ce48f8875302424a7c8fc9655270a18448eb85b10b0214fc1bd84cd0912582cae9831480bf597402e8763047201c4693896529ce017c5dc83111745017e2a28c15022203fca738ce11a0a495c1ed873d0af6237446f887119c625dc08687dd0b9e336c217852b0f1e337420786890cb2124a02ed65d00e208e4121805f0f3a1d4c3e489d70756519c2f082a9051e2efc5dc8b6f0ec601742bd85d128ba1ac445f80ff11a641ac960882105110a3e196828f1a590cb6a338ce30da60dec2e885d513c2345a154c3ab078247ec8fa80ff00ba2ee41548d1684871784a7381210f9218442d8853f2722196c9ba89730ea1017eb2e805f29ce349a02fc32d0472090c697805f24e5090e196873d0af60cf4939823900bf241c0388549110a0d7c12180b300fe560456d805f0811090e0388243110a30541e2879707c6519c2f08549037e4e2c652939f08f2149c15f8919012e1fd428d85c306f21594304831b24c212443828408867b1f243a991d4865b0b040384239847207ea188c3450e7a15ec2fb9470847308e4140c2c700e109ce1d583ed2976166c1404239acba05420ecc6b5014e27e4a7540878fa2072a038c08700e231b46228071010e08e40ec93bd01fe36443a48c6d04e60f64a4f870111c62e6c64c880301863622139d3bd01fe36441db874918da1c1c3e283d9293e1c044708b9b199e209c06186f903722b0465c41d9810e01c411c82731b221d2463683111742327c0ec8cd0862301c411c87c3164e0c4413787190c2909be0388e35164e3644636826f28b50c460388aab047109ce6368c4b199108e60388c6d010e0c44a33827304720cb40908340865b0e9410f8d6106923262139c239010e01c4188946718da09cc1968c9f02f62442196c07118da0cb416a4273810e01c46368cc900e218dc18885ff20da02acab7838d002a4a7c8fd85490bc231b40df86bf04e508e6038808704710c460388087047201c46368087049b07f45cc423998da328a103d56b0f4506f60108be903fa0cf2038c021010e01c41558c6b286e48cc6dc8c8f0b4e320c0de8b8d244a314c56e95b918bd06f60108c6b191e36e464187370af648cc2e2941918e650dc05081bd0bf207f462f823918a6200443e959701c221eca5e9203040d08e61b18db918d6047c1de82db01d7503c05fc3dd1c7a0932038c071017e00843ce8238817f152404380bf01d61dcc0ff80710f3a1f2c188941902a20e941b8820106ca210a1b8c55705320cfc37b431180423274afb8ca7074a1bda038c021010e01c40fd8c6b04730b4c15841fb80423312038c087017e03ac0388c6b030901c6010833d193a335cafb94e70dee33341d0857b00e22fea075c021244a169c9198cc4817f008404380bf01d6364411c81fb0f3a152415882d1143a249a11cc021073a3332075c1fb07ae084407541fb804210141ce8c6b03f62fa205fc087017e1e7411c83b72b261c1a11cc021010e02fc1cf83bd023e0d64188940f07a61cc4043839f07b2174411c95f32a7908e604383bb06e102fe05f83b70e0e08e463595928473008405f83b70e0e36441ec8549173a335c6668763293e17e406187c111be238466a9281104e1b7ca6f81b9055a04f45fd82390db50f5e01083d6880b008405f8d91199a31ac6c140bf867a02fc01081fd18d62fa21ebc39f077a0f4e1d481fd03aa2f721d4c02127e10e7e01080bf194d0e760108c9d03b22e721b8c021181a329c1368737218d0cf60108d3318d6329a108c02103fa2eb4a0a8a7e81d700845de81d919c902fe0108af2810f021c19e80be810f021c075874904220d040908d1e8423021c07580bf04220d062f085ff258225648fa433d8756596a14cc0211a0508060108cfd10763012075d65d01d605261698150817f021c05f874902920804b2e8c628403021c05f874928ce17fc0a482e70d3e3054a73832d078e03fcb2e82e718ba)))) (q (q (ReplayFast.packedGroup 6 0x9de2f09233021d09462fe8a2884931e643cd833a8487026c29c423980422cbc1048ce4845f00841fa417b80420b340bd421d810201741b282b7023e006416e94370f62261a108c5e1217d07d64eb81fd03ab07545cd87371741075639c8a9e821f017400c8017021e01442fe85e10c2212d43e4410f802e017400c85e10446005c0ea805d0032178408741d580a2005c02e80190bfa178410841bb8cfe2db2094c1a70375014660a805124e6044409481d380fe02ca0ddcb791b2a44743c291de834f1cc44468d95238a1e2c88f412980ba006400b85fd19ea01442f0808b021f14149ca405180ba00640df80170bfa17843cb9395010249cca9392dd0b86145c0508c1501fe33d4a7383c509ca043c02886890af21d5447a86ab09a2228c75d86710902136c10e8771149a0f1c0d3812903760d341a48c968377075468287651e6603747fd41298252337c1a28ca2821f017400c80170bfa33d4040827705a90146028805d0032005c2fe8cf5078a043c47a92730bc2017400c8dd92729014600b92730bc20f14040805d00324e5408788f509a217f467a88a30d56305402881a7067e06fc3cb952725ba028407f94e709ca0dc485e835f05120f1c09481bb03a6075468287651ee6037481741d58dfa22dc3f088f103fa2dd20e9c7870ef640a406e8f6e8253347c651873d19be328c6058bb70eca536c399410f802e305402881a729ce0f1493985e100ba00640df85fd0f2e4e54040952725ba170c28b892101fe241c67a86110e621ea4a9087550c72043c1af8771149a0c5c0948a090376074c0ea8d0483a71a34117858b1a3d04a60fa81291a0a0dec0e981fd17bd04a61bd868d03fa08bc2c58b71173604a45d4422f9ece037481141f5867e09440fa837b0d1a08bc2c58bb9294e3382117c5872122471486491bf219a3d9c19186b3176907d66828d1303ab34b40e9c58b0eca3dbc8e2846d22b5043e00b94e700ba00640df85fd0bc21e5c9ca808124e6549c96e86110f521cc460a805101fe33d45148371217a0d7c08781bb83fa06ea087c10f1a4906ee5cc8ba716ea04a61d381ba821f34546058cdf0d663962028c0170bc2017400c85fd272a33d40da83770bae141200bc01704ca005c02e801900a2043c09481d30042072c3a988cd1f020084466875301d21c7c8dd410f8252005c34c81ca80a3005ca738051021e3634a90822f0ce1043e00b810f13421c3c3e7410f802e0144a7395210e3a19c2028cc150222539c00b808124e60f142f6805d003204a46c694b32a421fe409d810f01660142094d5dd002f017400c8017050204a40fa81a9035608e42f383250a2207548fc88af14920dfc32d937508522d1c4f385708473008414081f5035604a419f80170ea6233412191e123aa0d0411c8cb11aa2351c1e7899c847311bc23491bb22d60c54020937083eb04a402e801903ea074e090832523f222bc0e98d0883eb0084121812905020cfc00b808100ba00643a988cd1f0247840fa95232a2a0f1c07180e91fbe46ec18a916b08da0c4468841f5867e0d7c7c091e1065a11cc23680e3237645ac18a8fde83a7074c0d7939b015a2352094c281002e017400c828d024214b4457841d03ea0924094847f0c5d04a60d78163025208e2146c08b0042005c46687530486017400c80811f020a34a8b815d2c2606bc16a811d01c603a47ef91bb09fa4d2a146c021119a1d4c0e582c91f020374146428180ba0064140828f0552179c090851123f229244e889910362058405942a98042090c00b8753119a0aa48f0878d23a90a3e0458280851b034481f42818042090c00b805d003206d40db8163024257dc15442438f96005e040805d003217b41e28c1524e6539c1bc8017034e090c6c695210ff20cf40e54243982a005c0d581a729ce0de4146927302220f1402e80190f9e0a0441180b32a42090ca9186012a2e01bc526424384861f3a140c7cf182a005c0d594e706f20a34040805d0032228ca8b8243858a0dea00bc37929ce305402e801905023634a598655002e0694147401781020a046c694b30d56539ca90873106f20a3493980a1182a03fc0e58ee52ba6140c957838b002e090a1c5c0211376344460c94e519610a06a738379051a3054088808124e60f1402e80190502548ca8b815d0f9e228c36288230166226c037872108290a069399527182a0444140807f004a025c04080b311461f3c0d294e706f217b43cb805d00320e2c1ce947f2a42111a1cec571113651fa1c5c05d003206fc1c590bd04a60ce21c5c721049a394403842818042539c1bc828d00ba00640da81630bae57dc1bd850305010de69398c150222539c04083c50bda017400c838b1b1a52cca9087f909ae04ec08780b30a4e0de40d58719092d0e2e02e8019182a0444a7392730f9e0de40d58371087e02cc23c8721092d0de602e801901160dde9399527182a04443fe809729ce17b43cb81bf036a4f541b8c49506ee124a1a0c021141634aa19ec13b1dca15c4ae992ae865b00846888c191962354467893ab04e50c5626691ec8623008460c8cb11aa209cc67842c58e420ad65408a27056a2a5c2339152856b11ccae142a980421d4c535428faa421d5439184470ae10a26b0580bb012a0aba140ca81144e444423690f4849b00846a04243804234441a68cb08103) (ReplayFast.packedGroup 6 0x2f0c13793950031009e16382cd004e2fb2079cf9100533ec40cd8fcc804f009c13886b10f3a0b3416982c70052063c06880f3076e3adc93780d303de40d481d86d509a2408437a903104ca03a477641ef81a60ebc35881ef05d227742fd8c4d0ba241120f7c3af0d624d0c8f38c6f09a203848db40f3831e03cc4f0828718c9063e3ce85ff1b3200441f0944d2c421cac099818f0daa1774308418f8d623f6c83481c9162100a60138271059a0b4c163802881e71ac43ce86d5017a3f6c4e3821a80531e74a7f801f005227840f78c6e80531e74a7f801f0d6200a43b180d3031e479c8f7829505561dba014c6b1120a22c490180f2804f0b1c169827107f6009c16680290d621e7407988cb11a647f43ef890515d24e5c3ac801f0bfe166492b82e881e70eb43d08b111b723112014c5db075e1ac43ce86d5005231bc053912f2362234c0f7886b003e0c1c2fe85110932380c2e1402787f20fec1f98271059a0b4c163802701e5086e5c281f1161d03ce3ce86d50d6203cc05e824704360bac1b6421b8bfe2b9c9128e7d003e086c07642478d62034414382eb18ca0db404586e281e71ac43ce86d5075e004475b85e1273e0a1c04b8c6501e6091c14dc1f706d9091e2f0802900ba48cc04581b5003e1d4c11385670ad2092c26d856113ca55742e140f385d24d0c5c2402787f20fec1f982710d621e7416682d3058e1774013829b05a20a1c6329395003e0b5c3b9832d1d6e4ef402e832f0ede186c3128693048e4fa417e826901060c6c49e80f306650bf617e8830865f18b49f48aa8865b0a6c2ee82c704e21ac416982cd0f3a0fcc1fd802705a20a1c632939507f20b5c3b982eb153228a404581b523e6487c0aa85b5143e112c1978403279e12541cd813904ba503216bc79d0bba4e5400f80d1065a022c16b432d8f3a007c54c82eb277a221c19681f705d22e243de8b80865b1f9462142eb84062c42168c5dd26610a6e163827115d20a1e1d786b1120a22c4901945d18ed009e0e0802901a20a1c632829b257e1344176802704ca551c22382ab8c3656fa14dc5b70bba183a143c5b7145109c616982c718f907be46d837506dd066657f86b116a505ae57c8b730d622f3a07bcafd1799031e5838c2b16a102d60a18145175d02c61c9802b061901b625386d50161004600890bb0e9201b407b80b5018e1d0207bc06d00222b9c175836d0c0212c414395230e9203dc0b582d3094e1b540cc81ef0163141c14d80b101c63f1a063c0c7064505ae19f83fb03960b2c206841507da285421140f780da1d241618322816b00f401d968081633b540738f5c80db004485d80c1050e0bac3a4840f030a1be41a082d110760e72008c7490032017418883e1058e006402e80110162385c99085ef027a1d24036829881631d2400c805d0622004414c8019028a0f840f485ef0e9201b63b48343109e237c9409241065a36e40fd401180220b2c00882d10e92006402e80b5002232549d883e103d2169c93e8093019e01b44a484130bde03fc07b847707a6108c05883a081ef03dc155841b082a0e9c2c28763069e1ce42e940f7862206140fd80b18e721b0a008c749016247ec1ce80b527620f840f480110e9200842f780c104260c8a008c0b527620f840f485a724fa024c20980430cd60acc00840b1816a4ec41f081e90b4e49f4049841300860edc9c580b10cd609c400840b18e920f840f483b72762169c9c5927d2c4202c205ac01900ba0f843a483b7037e05940b5893d06da02d4acf85a70b6a49f49db80430d5a02541cd832f058e0b4c06980210b0a008a05ac01900ba05940b5893d06da1d242798743016a5a044ae93a501ed0666542819d03263bd207bc91f141a0d5425787531eda064483040b582d61d0c279801900ba059449e836d0e920edc00781d70b5a0d6c05a84b90d7102d648f9355095e1d4c01e8f6d033a445a008c3e1076e06fc05a959f03d203dc008839b0b5a4eda05ac3e1076e169c2da8a2f276d02c605a81cb01560f840588bfd053e01741b6895d2ade169c9db8507053606641fd82c301a60084885419987c22ff40ce82c301a600840cc8f5e85374d6c1a0424fa3f64b8a11cd1fb0c2d08060a8824f094a0d1c1a481fd047205ec63583db00ba506420280190402584c206424f82a2130c19f824f06da0d341e382db14e64b8ca47829a849f0544127801704120d341b8424f82a20cfc104833d035b0b6c02e811f077a36e46358019281e38f40b18339049e06b2261c35102a112e604c92048917122c020842a852726841e2829324e500860109608896700844ba436d80420db2158c021056112be01088cc894f008461e44a5804257da1a3c021068d11de0108a8e884700845f8441b80422a7220ac021191d103e0108d58881b0084629440b80422cba202c0211a190fd60108d4687db008464143e9804235321f1c02117950f6e0108bac87b3008455b43d7804234621e9c02117f50f1e0108aa68777008455e43a9804230121d0c021187d0e7e0108b7a873b0084616438b804230921bcc02118190dde0108b4e86e3008458f4341804235ea19ec02116b10cb60108d6e864b00845894323804231ea188c02115950b160108d50856f008460c42a9a462488a147c1270e961502146ce0b1d2e153473b428980c64e9a140c0932ac1)) (q (ReplayFast.packedGroup 6 0x21cca4c406d86da2b343e284ff0c2901460b580f6802f005c16981b90561005e00b805103720b9c0a881fd037a0f8c1cf820103b101460dc805d003e50dca8b961310c1005e14582d3002e02f40dc808b00d9005e0dc8371002e0b4c12680a7017a014410084eb0a063eb200bc1b906e21bbc19f835906c6005c02882a503b205421b8c24d014e02f436a84a70a160dc47e340e5a5ca4e5206dcbf70991035e06b80db01ca3e121f4c773025105d6032954f25b205d21eac1b7141a0db21e5c24d0ad649a44a743a9835e12e21d3c0d309ea1d5c8e7432f865e067c0c58f00865f424c0c38f6a85ff1a3412642b5856a125c12642bb895a4fca156c4fb27290a4e2ef81b884f705fc209426ba096064479842458bea08243ab41e5931e4bea06dc0df01b63b320f1c495074e09320f0c3271f5612a47d641d7929e09320dcc79d02f606e400b86ef03ae0564008937a83af06e40bd8a730c2e0f1c9b0879d002e075c60a81e105fe560a0f0c79d002e0efc3cb81e083af01c40fb80c308ee09b40eb41e1837e1bbc0e583f3073609ac03880c303af17ec90c41b982f60efc3cb82db037229cc30b83dd037e305493995270736009c08b8291012a0a8c012827b065e0914312894909b2277c3b741b985b605ec1df879703720a8c52981d729ae296c01392e283af07043cb81b903c60efc902817b06aa4b8c2f68c1502b253c465241b987ca070416d817b0f2e06e41aa92e3182a0c1414941b982f606e4a93937a83731e5c1df920507ca05ec0cd920b03ca169c356809503ae4dea0cdd2ab142505ee1df8797033605ec1ac83e5240a54740ad809925560aec067417b82f6009c3ce83ca82f71e7400b83ed07aa1e7400b86ef03960a7c0ff87730dde553447087df104e237c94085f70dbe0d8c0bd82a32ab20934045943d07d207840dc82ad08020ea418e885087d3030406e87770a6e3dea0cdcc6b03350f56635819b0f3a2b9ca9183cb87da005a1d1c41104990dee04d86ca86df49f408742738b260936139824d1a1d05be0b7959b0b2e369cb1c4349869e16143b185f70ba5081e1d8820685b30f5426b42078e6e081a126c3a31686080c1268aba858b583cb0c424d849a2b9c1bd424d858a0f2c1268ceb05b20d14162837b148259f44bf801e849b0dec162824d07462d0c1f08a412cfa5954a8d801f027a32bc3148cb4858b093415bc2d30395093615b87c304990ade16983f519d60dec573801f056e0b142ff967d027a213c46f92810802352c92e8758856f0dec573801f07ea33ac1d18b43056e17fcb3e813d07aa527c314836f11ba480c3f482cd1836305c1f4834886df0e8c5a1949f0c520dbc46e9203075a34e46a483e995d21d6215bc3a316862b9c1fa8ceb06820adc53383e8856f0b3415b43f5849a0f2ea33837a87931f0c5e18612874709cc1bd80111a1d0d2620786af0d62304a139c24d06f617fc1e4946719d609cc2ef834909da4e521a4c24d06f60f24a338ceb07ea2d0c1a483a307d60f2a276ca0919ea14121fac3eb049a09dc1e4c20f15750eee1f5815884e70f3c1a483c9058a0eec1048b4304e636e491989b707e90f261e4927689cf383c3ac43c986f617fc1398c6d041e28241b6427387d6043c139820f15450eee10783ba84e70f241a4820f06da2afc8fd873904e62a2226bc34b0eca28b4a8188bd0b2a563a26ac4d723c213548f844d789ae1dec3c391d689af478c3be91c689ab1e048ea44c992f62c62261c97b1696028c61044b994060db2211c5b30c210f5e0a7964e87170ecc64443798bc24b048fa955f00c607aa1bbc7c50d75005e1c5801706210a961bc820916010a2e0a8822f84120cf20a4c28b00e1005e1a08185002e052416983d082930b4c1524017830a005c1a0405187ae08241bb401785a6014417381490412108c00b405185a6014425c815080a3014411744b9841231ac19e43cb9ac223021c5c3cb07150f4e04e839a8717083c0a840a792f6029c1c543cb85a60d021c7c9bd12b90aee1c782ba878f0a8c013416587ca48140f48165135d06b61ac81ac874f0e9c1e583c707a63d2a258c76310c912be39e8b628957472c09a44a58c3e5a3a24cc935279d108eb09965d11810f8e1eb81fd07c5106ea1b810e814f029c0518376882b19b4a0244138aea155458b440f9a761acc60e440d9252012ca95440b86c20c321b8c4eb09ee356a192cfd101ce4682152cc6b021d005e00b8371064a102c0ac82cf054a2c02202c6c912390fb6377815887b7328456643d3879611647b343cb874e0f1c23784571e990f1e23984711a010e9e54193e308ea117c8b841f9aaa62bb40fc8b3687430e840d0818921250e8688a818b20ed0d1e2d494248687152c2a69098865b0df4a844327a1f244242558fb086475304213880f0bd10c1e2d5937e85fb27549ca421b8436527a17ac57b0a1e24e2137c34f04dd04de2888519026d0bae241844685af436c8ab82a720050b4630a93730c1d0a1e1e5832684e315844dc85c284df17dc3b1858505e9091e0a19257043721fc20041ef83ee01c207dc0fb0735066e19e818f83e201c2013c2c706460b1c0c7802714822e1a013c2c7004e31fa099c72b0265063e01382c718fe0b3416982c7031e1f0c0f881f71622149c1b6418f858e0b4c16681f103ee2c4454c85df0f86) (q (ReplayFast.packedGroup 6 0xfb4b0d83571afe341439b8f311e3a0c7478145b38072098c1328f250a760bc4a258cc7101a0fb44298d7f0e6e105a2d5c69708c9169e80d81dd211516562ca8d5d0d6630c21e7ce87079e3a522d1cf6b233e0f3c23184532382455c9f0917e8b433da4229917c8a7714ec8ba8f61086e45320f9c1f316bd167e8ab913d08ae3d022cdc763293e50e43c745998f5241c2257c4af1645165e7bc9191086e45a22cac6b10d5e307a2c9cc2f1ab50f4e1e985c28b2316447a78f6908623cfa2c8c59122aa115c89d4591849a10dc8be458d87aa42ac15a458b89fa457a110c6270c363aec110458781de594c01c8f388a7714ec89f84531e8514ee231853a88431c740f143cb94a215842b483ca864f125c41c8128857709ec09a89d72095078619382bb03c1066630e84210941031e0638b010d6606622bac103020a2b8a080cb6302020a4e6688103164506b6500959a82e315d42ee84ed0bb606b4a91932f07ba0ecc1aa9551052605c42c583fd0c16161c15a458ba7b6162612d838a8b0f0d541d982db2a0a0b4c934858384aa1362149c355076613b42ba85db035a0a4c16d84070eda38f4aeb93db15a6182c3e282b52a0a1a6a2c0d05f0326444a2bfd07b031243d2276c57502c60d6427681b48af30e8c8ae457786b221044a44575835a0cf40f885748a03169c2d48500835b17ac2f081ad06da07dc2bad52300e1140699a856a84df09bc0c0834889fb11a4218918685b3163c16c43ad949e003c2a1437599962aca0b2c2d3062201b40b2967d0d9d05960b28310845f028c1174165959214041ba8a8b02ca232c8fe82c32a5e2a620b2ca41159e0ed40368a610bb217fc6cc836d24e2514c5528ac7271e0b0c01f84fd0e5605921baca41159e01b45308acd075a01b453080a3159a290456788cb11a647f441088b506ea527a280c06d0d9d13f60bb8e1707c217fc990438f8bba27ea136c4bd0a7108be1368936823f0b4c28084fd045e0544107836d021e047c1c7422f8a020544280822e81f303e4ab1454f8bb62b54a9542f785ee32042a7854b20fd15ce7e18ed1081e3f122b3cfbb08aa3f122b2cf7508d23d1a2acc45b1181155e2ab85592032113c809455983b211548074557a02e404422890228aab155480190110866408a2aac5551ffe11a480945558862115480245538aa61e143be8ff88aa740f43c58ffa8aa315247e58fbf08623ee22a4c5491f6e10cc7de454988aa11a47d945459f6a3f142348fc28a7f29440944527a46204a202ec05d00310a9615281fd0a4d149604b85248a773d4c20a8f6087a30f44238c21d021e005ea0c801688d711c4235452d8a5a115421891628a5b4714219915a86f7176c288948d06f6170a295cf551ede14a62188f448a4f082457a452589821282290c4cb279501863398061042e1914115869d100a1ba419b87610481143e10b866d00b21a7440888190c325072286c61b088d11369ab844c8a170344067806b2cf9141e2839095030e3dba283c19f03163c1226fd3c127d2137a281c5e100ba47a400c43af87620ebc58044f9876a1c1a27bc9d523d113be8f484ed8b5227548b392d489d717f430a86110906531220dc1f10835082e104820a89af41440e48fb88993082c0fe8aea89732ce40fe8aee895b3f647db44a78a9e3e5a24bc497094e453421891a0894f113c20a9158892f460489f839f22e912562ed8e6a8917432485b8431215d11d68b0839f238509662fe834704b20bf2211c5ab084511ce22d846717b511c60fe81f1166d11ae5db820915d9106e1048bb888070cfc6b0417ba332475c218916c810f05ec043438f87d6106c201805d2466506446085a90b4e005ca11838e889b1134347424d88d60932236c46d049911a6234824c80f301e4126446f89d60932233c58b0499119627b824c88c7119c126446188ca093222fc471049911762c1824c88b71604126445988c2093222bc45f0499115622e824c88a7116c126445188b20932227c457049910de22a824c8867114c126443188a2093220ac44f0499104e219824c882310c4126440f88ea09321e7c47304990766237824c837b07640de40a78af6029a17ac3cf05e909ee13d8a5c86df43041b7440b8766102a10dc3cf04350a3e2f2828e88070fac087405980b21052200c56112ad02c61c280b087eb194424543ed852658c21f1c009080509d6124827487934c4cb2f82b48263194453d4015802a04c21cfc46304990dc69d98511146d0d0e2c6824c84434a2c11087ac85970a7c4608d45003d0ab62888a1b2766055c06442a5967a07c45df420b976a07c459a41d9868642442a891c4837b420c8bd854f231505ae10784f482971a9c2e140f78926078c27d827e80f701ec126406d86da03dc27f8acd1d6e0db407b84d1164e13ec126806d23f6004453c8a8b159e17ec35892b9247a241207bc0f706da17840a582ad049a13dc2f0814b06da0ab412685fd07924e5c07b91fb15162b3c563868d0d62174441e414b80da00643b48011063205dc3b98a790296423442788e3100603846c440f7802203dc3f182cb159903de0088a7900da0c641b680110bc22b34165879501a200640bb8773041501b60368eb701420edc55680f7159e1f0c93740f7802229e42fd836d23f62a2c1d786b1103a0b1c54c40a78e0210dc39b85d106d6) (ReplayFast.packedGroup 6 0x7646d8424f879e36b2111c02105d6312c127822285d700842fe82eb0612139c111c021007e058c11187528613008413b85fd05d6058c2ef87bf0f521eac307850506b2136c1918309079a548422392d48647010419143cd8a320c24a57803b02720d7c12f435980420bac3df85fd0bbe183c282803f079a144491080c88613008401f8163044729d4111952c804303040b183d105a6009c03883410a120a8c23280d10042034c2d342eb85d611c40e542eba9fe0c241ac82eb0ea50c269f7816309dd05c60b891e902c60d645218171272a15c43b5866f08ee141418485770f910c2620283ec8447058c2fe8359148615b42dc857102e213bc337830927fa12dc111835901a6094cab9894907121f2435484d288ef05c4111417ba2864614234918d0b92099c02a910324d21e140bd42eb8bbe47a2127d3970bfa058c1ae9671276606d434082ea846725ec60f80a31691084e032850e82b71f0c13b415198da0202060c15100220cf4101952302ca0b34912951d0bde03040ad8027058e0084100c2130739056e169815182a2083c0ad815081971d74065415b8402056c1049523067a23046dc810f06da093c450847683370624794415b85160f940e08011067a080ca918165244a0d74a8e85b502b60b6c1d9852f097608cc0cd415b80220cf4101952302ca54741ae815b0c7915fe219857e88e30b4c145c28b08e24d9a1e8c3d114e5162e16d835507664f141c5414b87a6052a148c1bf07660f7416d852f052202549cf4587841e2eda291cb490412345228fc0850219143e2ed808d148e263a27ec0550d350eb61d684fd0b16115489d43ada2aa46fc219917c86af11941ab42f1818e07c402842cba0521dfc8134257869e2c5a090c05103e207dc063812106d9037e48b805080ab095434a92610ca6037c02a80ef04c6194432786970c3618e41658447062e51442c3825705e2143c1d68ff3203656947f1450f9e32093487143ad80b23d7c126919e85e343648a580592001095e40892bb045a095c40892bb045a0bc4793824d22090bc61788f6101ba4072165c0df0ca21a5c13284b884af59dc8794215a15a10dc85a405580aa085412b826504aa3c8406e8fee84af085402a86970d2a1414251850904c6194c328864d0c9e18e42d9826504aa095c7f680dd1e35095e12b965f28a224a41658f151e3a3b7477c851f0b550b2e12680dd1fd5095e03c8feb01ba3c5210ac0550d2e186c18b821504ae099412a90dd086e3c6a12bc21500aa194412a90da842b186c34b831700aa194410a825704aa435a12bc6970c9e194430d8317042a098c13285c708ae0eb210ac61b0d2e0c5c02a86950a0a128c13186530ca2193c31c843100f2095c869878b21c101e612680790b8d015634a869704c61944327861b042a0b2c18b805504ca171a02ac2650c360c5c28286530ca20154287824d08ae1e2c878450f8c360c5c251863900f20eb63c58f2280f310c428f8f0b24f63c9202ac6510a12186c18b864d0a0a177419b86530b96015479d8f0f1e9600e4a2588050dd222646e48eff05464c2a02ac61b062e142430485050946194c328864d0c9e187403c805501c6143c7db8e5f215a44dc292944b0a76201437488990d6e41ec8ad83ad0801143e30d83170ca610dc85a8fbd2896201440686e910a64b7c291917f20a619b4007943321010b2e34b803f0d2a142428285dd04c6194c328864f0c3a0b2c28782650b9a3b8c6f38fe920063fd403c8055086e038ca2590111f0e2014b2f85250dd242f435b90288b9b1734126878b1fe117363c58ede8a1f409c8048265049a3ba2165c697007e1a5428485050bba098c32986510c9a193c30e826501b203741658f311eda171c76c8dbb0f0a597c29290bd1efd0b2e01f85090a0a177430e850f08b61e2c3be82cb1b3a3b347918f330a4a10c485e8f248a1f18e479d8f0f1ed200e428792611ed5171e2e385b68b2f3b9c812824d200d13862ee850b066f026c04984e0842b186c34b85cd062e1a5496f85090c9a193c9eb82190a0a128c13186530ca218e42e785d104ca165c79a8f7d1e8e3c4c7ab869d0072512c402880d0dd20cdc42982151b9117461328f808b9f01dc03c85970b9e45ac21b91968b9f015431c85cf21f642c48a1944b100a1ba435b90c322da0c6452845cf80aa086421b9195220642e4336869d2896201440686e90fa6214c11f8215882e1cd410a45cd8d2e1a5496f864d0c9e098c32986510c72099440d80dd1efa3e047bc8f471e2600e428745cb9e5243d421b90fe8b93172422b824d228517267ab84311e8d171e2e38f4308623d4a2e3c457049a44fa2dbd159230210dc7b645b39b3207ac47a87c88b5707745e844b98972451479c8457226912e625c824d086e45ba25ccf4908623d6220dc41b097114ee305883e81bf1a5434b85ab01be0d5e2378d5a81bf1a542d583410ca2193c34b861b06ae14ec2238443062e24a46b8846701be038477040df862e037c801453b84ca194432983570b561a5434b864f0682193427280e90b66186c30f853b04c63c8c3bf82f11e8a331c1f68d7f0e6e1dbc4948d708b67099478443578d2e1054231864d0ca2139434a85ab0946194c327861b0c720d5c2d982651e150d5e231839f0682111c22192a928a224a46b8826306ae331c39e8f6c86af))))) (q (q (q (ReplayFast.packedGroup 6 0x2c424c418f8f2e56dc5289591024e4dda0c2ca3b1b5e1a0c6d94151802e16d41cc85bf0b7616b4308853b023e120c19881b508965a1c74b8df71c95031eaf4890a8057005c2da83990b7e16ec2d686110a76047c0e380c702a2120c2468185016200f40c792ed0ada0a7c146802b07260c3c1cb8399071a1e5cb43923111d5063e00b836d0b6a16b430883990f2e16ec9fa87c9059a06ec6fc4185802e16d41cc85bf0b7616b40c2861082a3005c2df83990b7616d42d68611038e0db429d811f0f2e063c42e8150831f005c2df83990b7616d42d68611038e0db429d811f033e06741988e48830b14ec08f8330818f005c2df83990b7616d42d68611038e0db429d811f00560e5c3cb819b0322063c162813527ea0a843cb8203030a031c0cf8e9a832306440ca8dae8337005c2df83990b7616d42d68611038e0db429d811f033606e400b85b5073216fc2dd85ad0c2214ec08f87970d0d06e63cb86d5037206ee10180c683733a6c0ca8e008337005c1b685b50b5a00ac1cb8399071a1e5c2dd82c5026a57c401e93f500360a843dd81f717fe01446ed418f9bf6067c6c941858f2e031c36a8db6829325740a44175802e0f04a5441598926075a0a4d06d002d03064b38016816b005c2fe837a810f1e140764017802e0a2a038c15d2919005e16981490622056400b8111067a03040c7401782b20b1c0e583fb016a0cf400b834101a612cc0f8807115ce1dcc0ff912b068a0a6200bc3bb029207ec00b808707b1005e0a4831103f60b3400b833d004e05d41a0822f073905d60fd81b9030905260fb807102b200449be40b5839605243e7400f8402044403681f701760804088806d010205d400f845d277a0b4c0078011058e02d41ad819b04a624c419c91f70449066e06982e91ed502d601382cd003e1174169817703363bfc0a280b5037611944f5419b82ee0b1c169826101a608920bac201022201b40fb819b04c20804088806d02ea0b1c16980d30022089617483a08337004410081750176044403685e1277a3adc00781bf044a00fc16685fd00864b7430885c307f614445e8834303363bfa112c17501760804088806d0bc20b4c00794dd07f6089477e81891e4d0896008822482eb080405d811100da4ef475b80430bc2003c0408011037e24c40fb8174844b11945eb4175859a17f416986110c1e0fec96e853b0a22157c2008bd1062a0d0c0eb85cb1ede0aa43bf8f6c81770b34100811100da07dc10082250176044403693bd001e004416982c706b6034c06882e9074203c40ba8f6b03423cba112c201022201b40fb82c7017604440088177040201b416980d305d20e84130832e83a305140a18bb1014e2ea205dc201022201b49de8eb7008617841698081076e00440df93950bfa094496e86110daa4d2c05d95d307e60fec04a81d10522170c1cd92a30a2e0c0c16982c7004e034c1d0827918022f240618ff683a30b4c16381f701a61b5402882e91d6505466d781a11b3d044610093bd1d6e010c2f082d301020edc0df81510a0631b46c8805d272a04441f983fb0bfa4b7411282510ffa02540e8808b0471074602e804303a228c40d295e4844b17f41f9853b004228c404a8224829302043e3400f8102003c0a440ad858e0342007c00f00da140c1fd80ac83a31d4c96e81bf273e1b54282809503a102b6007806d00ee01742f093950a0608e430487c51d6e4ef402181511b2231b404083b7037e06d446a80ad012a1b543a9804325ba01dc28283f303a328c42e18393005607442b58481087a11ec3308248801f17849de801102fe003c17285fd0c220fec12f89e90561074652881d104921dc4394814a85cb003c0408011003e05fc0bb80770ee61d8c283400f86b64ef475b825f001e0ac2148c5fd1d6e4ef402185e1037e170c14881368563067c06e819d1fe9097e0cf89fe847301741ae93ee840302040a4c2d30561020604082d3039652cc9398c6701020edc937808105a6072c2818c1524e60524b0585ed076e4e7c04a8b672ba601b43d78797002206fc181817307360f7c1f783a103df07dc17441499bfe02061e387c30f820d040dc8011029212cc0f78081004e01c42fd8200810302041b68081047102b693f93e7110e02b40789355004a058402e42238cae2c92105c2ff22f5074e28c92d4835b06b40e982e50041074e1ae87c8835b072c010816309d6136a0ccc1c5038600920b8d1ab229a11a48d0410f84161322010c021035a00fc0cc822302c617f430584db06be290c12f948d25aa00f40b885b90a3208dc087836f05a6074c282424f8e4214120d6c163049e14440d694ff06b20f42127c19902c6093c1f6850323d213dc0d781b50a0213b43b68dc3255d0fb62388508849f058c277824f05150f3e8ac91810866470a1e6c40f049a459215bc5651ee106660cc8615056e03041e842b78332185415b435986ba06d4127c35d0e0e094c4cf419982c6066412781b506ba14049ca828a8613117c227839f1e6d093e0b1825901820f441af819902c615c4169822306820bac232910c8333058c0cc835f148506660b192a903320d7c19c4199807e058c3b685630aba4abc009800906120ad412781b5035e0d740cc847d098a272c1454199a15610a40cc853886131c74175c05524d1093e12782eb1d16103c6d442eb88be) (ReplayFast.packedGroup 6 0xd5c1698265091e177202cc1e101160d1c46b829903fe035c19785bf00b2099406f4461868e0b4c11140df860e17340d185dd021e0b4c6ad82cd01be009a0f0c08b068e235c18380d70b9a0cbc2df80210d1211842548059021e0d9c0f045e996b607c45eb452389e2148a2f3c64b0c86432a2f2d0f108d243fa2f0c86d063a0c7c84a456d81de415c17791048aa702dc05e80970b9913ee14c8a4c873f0e7c0ec84a8873f13ec227839f227113ee27d91468a8b414c827843320b9131e263843108d24152263d05108aa41321ffd0f508aa43c21dad15321ea1e248ac41e1a21a292c8d6405984ca022c23784a300a601fc02c81e110aa12a20f0c08b0946014c237805900fe466c8a3843110aa45c202cc08b08de128c029802101ae16fc1da805901320a0448a854507fe25ec05284692296452412d81e080b3022c23784a300a6096c07784c700b24aa424a84a909f710c48b84059894613ec23483ff2352439402c901889f7128c8cf891521c6405c02cc0bd00b209f4b4144c7a28a451c25491670f02453a1dac08b00fe021414c802511aa1464263801683c31bc415083b504c20b3c59e8a1703c112a624a845508d244d224bc29908ea0b42247c4a9021d11d638e822481cb194407242cb8aa60b2c7fa432583360714928429d9a2a13c46924223853213f41758b8a83eb14442e7417182e211d40ec846122b1064627e82eb1431035e1e082250346066c0c881f50e1e28d427e85e1044a0f040d1819b03ea17ac19781910bca1c3c51a84fd00b61b5414c829d01ae0b0c16840d7892206d4225927501a2035c3bb87850efe0c920fac3c1065e06442f282250b7e0ad40d282fd27fa088c0fa825b0355088e1a38299032206942b682fd0d020f040cd81a305a606b45288f170ee107d62df846a835706940d58299007a059c0f386232c4204e20c8c1910caa07d427d85e70782066c0d1832f04464d649da422384b613ea0c8c4fb0bce06c41e0819b065e088c0d182250bd60c9c247819083eb13ec2f381b10782066c1978223044a068c3a985eb03ea0b4c51a85e9088e06460c884950f16125a2f5c70f146a022c27e41f58782068c197875309f6179ca9b81b10336088c0fa85e9891e0c9e2b4812883eb068c3a981f5064d179e1e0819b065e088c14c822503460d1c2df8cd906ca022c13383671cde235c0fa85d702e2456423091c289f706dc1128717044a0fec27d45e187820cbc04585e50bc20ad22f2c04b214d1786387836709f5175e233841a8323175c2f0844f03211786879843121f9177e407812888e711cc2ef919f08aa45ca2efc1d908a245fa239d1c12312113c8d441f388e6116c23381f31a51149e34085268bbb46fc8af839f234d176e22391670a4d17668e0843322fd175e87f9105082a43d224ac495228a44dc2289152892b12548b784332335125620a846122f5074e2e98511034a125200bc1d3002d056e0ad801689c3138400b453b8a76005a28fc51f002d084e10980168a07140c00b44ef89de005a2e9d671002d0dde1bb80168ba34b5400b4495892a005a2e7d3cd002d0dee1bd8016871f0e3c00b450b8a16005a2a7c54f002d03de07b801684a3094400b406d80da005a12cc259002d17369e380168b9332a400b44238846005a2e3c8cf002d103620680168b7f18ac00b44ab8956005a1bcc379002d16d6520801685fb0bf400b45b3a9ba005a2d5c7eb002d169e47f801681cb039400b4347868e005a183c307002d15f68e5801685a30b4400b4577a3d2005a2b5cb33002d084610880168acb1aec00b410d821a005a13bc277002d158e4808016850f0a1c00b455b92ca005a0e3c1c7002d12d625a80168a5f419c00b450f8cca005a284ccbd002d140667a801689ff253400b44fb8ab6005a27bc8e7002d13b6514801689d715f400b401d803a005a066c0cd002d139e4e5801689b727ec00b44d38eea005a264c69f002d12ee3dd8016896f278400b44b3914e005a249d3c9002d11f6319801688ef24a400b44719cfa005a232d52b002d11769de801687df59f400b43ed9c6a005a1eccd99002d0f46b2a8016878f31b400b43c1a72a005a1ddcc4b002d0e9e5938016873b22b400b43999d6e005a1cbd2d7002d0e4ea7f8016871b51ec00b4359a70a005a1a2c95b002d0d0ea33801686834cdc00b433da582005a198d0c5002d0cbe9cb8016862b4e3c00b4311a5ca005a0f5c1eb002d0b969c68016858b4cc400b42b18eb2005a14cc5fd002d0a462ed8016851b1efc00b428b8bfe005a12fc7c5002d08e63e18016846b13fc00b422f89f6005a112c615002d0806308801683ff183c00b41fb8c1a005a0ebc60b002d072e30480168373178400b41a38bbe005a0cdc5dd002d06461cf90f0831f1edc00b41858c3610aa05dc773074d00ae00b802b0b6a0e642df85bb0b5a184429d80bb002e1e5c2da85ad0c220e642df85bb0a76047c3e4402b802e16d41cc85bf0b7616b4308853b0f361e640158bc902a3005c3cb85b50b5a18441cc85bf0b7614ec08f87c9038e05440c2807707f628ec11a8e04830b005c0a887970b6a16b430883990b7e16ec29d811f0f92071c1fd81850912064474b81911c961e642da838d0f2e0e4c2dd878b0f0a3aac7569255031d06461c68797072608d4b4381a3031f063c1998163034a)) (q (ReplayFast.packedGroup 6 0x8f638b81710a0a065c06b83c882e327d411e817107f6141412742599ede471422c9182849f27d40b8939d05220d641a3859882e31c543878170847b40cc4fa83d48477246c97d41f38ec6043c0f9841b0746456a115c45b238907fe17f82a4819707fc065417183c60ad40bd939c811b02340b8808506da09cc8d1877b233508a67de84511f9501c60cb80e105320ac423a8070842b0a641488a46832f0e7c24a40e189720c2425c80e11e7610547a5417b865e13a41e4416789260f9426487c8826310dc7b5407980f245fa074c02d04ee00b4235802d01d20a2c912826504c649d412240798b3e09347a8402d8262018433a867704c6099412e82cd058e009c0da802d09a611840ae85ab05520aac28280d100f20ba4061c0c3059500b6098826504c606d416382cd04ba018433a802d02f6065c0b38239074e0eec2da822509a21fb44d3419782f60fb4155807882f70d5c28284b880f3167c2c886430946138403c89130b2d059e0b39266805b0b1c1328263026203a40308627057a116c2e5877f0b6e00b47b882392bd2059e91392308263098c13281b7263e0fb433b804b29fa134c00f876301d104560f882e881df08245aa40e982f603bc33b80e904ca14a47aa40e982f619dc08a80e902f60994a2a86771db619ec78f86751ef604c426580ed0946059c12e8f1082cf19141158283100a202437488a91b921b7c21a4131889204c40b3417b81de03a433b824d08ae4504a2a80e31f8103be33b82651ede460c07780e882cf098c1ea40e98cee03a40b3918308a609947b7416781d219dc227845f022b09947aa40e98cee468c8bb845704ca3d8a030c71d0e3e0892016c26300c2097413284fd0cf219ec17580e9005a460c077c43722b651540718fd281d3038498f80e908a603bc87196532346415c2b693e5063e065c4088815234a4aec41b8dd506a609f408a87a9055503a6074916e81c312e42298463226d00b6131806104ba13f433c802d257e059c10a402d84c6018412e826509fa19e433d867505d605ec98f9455005a038c7d3402da7ca0c7c4088815257620dc12e802d01c63e8a016c26304ca28340db8acd005a08ec114835304fa0fac5f980e084770bbc0718f8e82f7198c2c8817b086e015c8ae90db215a167c35b8219005a191434e823a82f7198c0bd913722fe42d486e80390c961a7410b93e50477204495d889d045a1d7c173829f09a654820b3c4fd0cf219ec331864f257e059c0bd913721ba1ea4325831f055609f44034167805a189c21b805722ba436c35b87a910221d4415592bb05ce09f4114406184ba099427e86790cf619d41758f290b96435485490ff22324454229910528aa3ebc03092bf2225038627e8663047a204495d826504c619e433a82eb005a038408a85a30de6168208ad19d220a19141a6822c81c303842e590ff22324454889945500c23eba070c34d047619142c8945501c63f32059c059085e0a640cd84ed00e2144452485d309a600fc0e9407184ca0164217811500e22b9c05980ad0aa902ce14c807115ce059c05984ff01c20b34163802712a218c406186df15da22cc5ba420b898e41720b3c07100420a6427f8059085e15c42e885172b2a09642828a4d02ce06445738115059a0aaca5783ad26de1554163802712a218c417f80c303561ac45b841ff83fe444421890f683ff10bc21983fe8167055c03281a50b7e0cf4059850480e30994038416790b61742038c27700e2147c235407180fe021408a8059085e09dc0b381a504b2005c282807101a207fa0b3c07f010a045413082772a6e06c4068815702ce07fe21c82d483a70a6446a856106490456020842b101e0fd40108059085e2944317812880b30a64042807f0116008402c871303a612d408a81e106ce0fd4215880f0a7d074e02c808b010a10a4213850d03a5045608a807f00b21c4c045808503c20fd4215861b04ee111c15285d70415078619783930a22141425e81c6822b0164045829915ce0574a8a88d709de0df4288832300a612d43e440cb8bca440202cc26500b2022c14c8261022a07fc19480ca835743a48e082a72045032e0ff808b00fe215412d825304c2021414c8277095206940d5819b096a08048b38447025215bc33192312a4214643d48113066e545c21c82a50bae0b5417f915321d2470415185e7237e47142f0869d019506ae130848e82cf106c152810f0bae0bfc1d19152822b099402c808b010a044408a81d302a207840ae824f09dd0546045829909fe0b4c57382cd0daa0bc41d6411580b20994088815104a6022c03f8299096a01c408a81e1058e009c29b80d10aaa059c17f895082cf437c1539188822b0a6428885cf022a0322038c2990336080412d826100fe0214a9b816700e20574a8b81ab0ae2033c9fe83368223044413b44a98116021414c81b111aa157c247803f0649123e14c81ff0116141428085da865313fc2ed4307821e106c2eb857883ff022c14c85110b9e069419441e184ca022c14c827703c2106c89b917b05fe0e8c08784b50549078613b85d681bf066c282405980b2022c06f8461092d037e045830701ae173406f836705a60d5c87991450f1a451a06fc08b068e235c18380d70b9a0cbc2df80850bae45141ab810f122a0b3c2a9405981160d1c46b830701ae17342df81e100b2) (q (ReplayFast.packedGroup 6 0x5ec0f581d9052636e41078ca283d71ce41d5826e83b3097c08f816f02f606f610781b384062cda0bdc0091566087c5638ccb1b725974552416f809a00240b7836d1592066c1e0416f823e097c026800902de07e40bd8205074a0d445ab832f2a462d548c78b2882f7348459b832f2a460ec468f8cdf054e463a0b7c25f009a06e41e088c0823f0a3412f8009159e083c693410f918213fc00f40cd8a0a013608f8009046a0db403d810f019a0132098c379007a24c4b3c8340809b047c00482d30e4204c4130825b0592298c004811f046a043c145836d0a0208040f3839703d60a444988387061a0132098c11f001208d41b682730e423dc2051c13112f6028c5a9413192f6309a015c385005504ae3b18070821f0b4c0878009046a161c1b6410f801208d414d40158a22088c00a40e781a60ae4259404d8ea6080c107804c80eb4eec3fa404d84ae0aea010c2f90269007600e80211f323ef2010c54b094d00767ce8fd30a9a3f02004c00906ee008400e8bb703e20074004837704ee2cda00ec00900ea07f40048377009a09dc010808b003a10bc07385f72cba0bd420d8209244e2b8a073c27714ee100a010c0090aca00841a18773023e0a2c15884b501161c741c140e181ce4c6c76d4075851a159200ec009023e022c3ed400980121c7c026802100120074a32823509d24c4c3b1845b238a456c2368f6e809b008447b401d804223dc00e802106ad00761a180210ee61d8c0268009046a01c400e805280e314b4165914108d2462a026c02111ee01343b18061856e0962026c0210012056411a8f0d094a1dcc53d840906be52040d9400980120a940108225009a1084460835f0352099c3b980e0809b0084b2f93130042089402682b5073e05ec4d2400985a60184038802100ea1114221965f26261c2c004861b059e09a40d9842b024e34f2038c02100ba01c40cd82c508d503860de82f708a20764154407180e2008402e82cf046501c6026807104ca08a42b3844f03b23efa038c07101c23eec22b8ed081c3117c2278ece80e33f0c7de84531da5018601083c9032e0994070404d804201740268061032e0a0c162822504be11aa026c02100ba0b3cb1f844480430a6425a804d05fa00840df81b9069a0dbc10e856302de4b7411e4021859e0bf4010804d00e21094528804d05fa01c409590a509aa097c8f690ab00a606bc0ae8131021e11bc4bd857282631c8426a407187261c84197404d865201c417e804d0e4204c2026c0710e420bf40388235009a140c277815d05a60c1a194c71f00e3013417e832900e2038495a94510b7e0a641a389bd036a0d946e1407185fa0ca42a3807086530ad41e68196809b0a44288853d05fa008414c804d14460dc2026c2fd05320ca4280804c865307d42e9893102b101360fa81270522144429e893505fa008414c8447255e0ca415a801302c2286c11a804d26ee32fc85e43e589ae115425640e583c6124402580e4879b10bc02c42fd84a2047c197808b07d60bf41f28343079a294415a89f308590f9608f85bf07c90fae08f85bf02ba0f961bb846a879b047c1bb8496873f1c5c273438383c60ad44d2837711821d8c0f19409056a26948f286ef00ba0e7c3bb93f9079a186c2b5831100960e0c073c0e701c63d8a1e6c6a313de4fe21cfc9a512863afc4f7929287073ea476d8fd51f2a3e947e9866909c61904226435785a601742354353851611aa19bc1a307810a7611c8224840f081c1a9829d09e2080c19b801116b50d4e14e835306da13c40fb8bd6853b0a741a9829b17890a761ab829d00222d241018207840e0db21abc3eb06ae09dc107836c86af356c1f58522840f13941a9828b05a213941a982c50346171414582b106860d341f78ae7027a007c10384f11afe2d6c3148d70840f2d246ae8d55040e33da1a9c4e5069a0d4c5a481f117890d4e27885e8869b16fc02e434b8a261c8c2e44337841e3492191c10315c50a4e1078d1e82e3079c0f483e70e5505be023804b0679040614982e7020a040200ac2b5045e0ca40ac81f5064611dc2888291053205c424d849d097e13040b7801508820e0c1cc82b5046a1f241c9416f83ea11dc0ac92a9255e10ec340893509ee0e9c9178049265e05bc1b48268864711dc3a285110522046c09389c9174a0a641178235148e088c0ac832302e20ca619483371d2a09347314337881e11b472f43299b6236b42348da08647126c24e833b0882009218bc29102362512184c19b03f5061613581931ded03a607484fc82eb061418b403b80764cb40ba93a4859714b48c142b7856e3d5422a8f72856f115c207918a8557064c0c4905306364202154c76323050a9e1a8834b19bd08a61148fc2828329940a08b2c854b097c11242838522066c8f6424f8a22088a09dc1a3027508f614c82910a2205c20f9c67909f904c615b83cd238e11b48ae407980f2167c218813082e314ec1004141828a0504578408d85fe166a034c2cd0da9016e0b8805b04be08e451a84fd00d20a9c22382b480d3016c12f8239146a13f4127405b82e21c5c1ab805b0c9a49a427e85050cf228d41a380e103461ea41119071058a0a7c17b81f30636305202dc717054a016c141823d06ae05c415382b500d2459c04642a78e2e1412152c2830e2e14140bd42838e2e093e0b88505032d) (ReplayFast.packedGroup 6 0x78c0ac802b045e021c1fd83f307f2072c0eb8a3b036e06d402580f1012a04e420e809d28b2026204ec04b03820f6412184ba813301240298159010e0fec0db802d00ba06d4078804b03c608bc1fc81cb03ae28ec04a81390a660fcc11c802b00120fa414281c50a72052c9fa8097013a0c8411382a105e10256016808d23ca10b4187858b0c3a0b7c4ed84a107b2004c0be40878092014c0f1822f02b2021c04683632a36479451d961a810f01240168087068616d41e887530ee61352043c4230092014c0f1822f02b200b402e808706ba13e438381b7036a02f41c0804b02aa0a14056809e810f00b43b9804900a6078c1178367147604a2029c36700a501a6316961c80b30264159850a80a7014c0169409009206dc0da80f100e6112c949805502fa16d41e8852680ab0f7419a837f0e0d014e016940900ba01241fd81b7036a03c4039844b00a6066c11782c5056a0f8c0be841909b204e2029c02d07f606d403992930c4a189c22581b701e20fe41f982392812012402982b50056072c0eb805502fa07041ec89db0b86146c04686050602575202ac04909b224d4094405380120fec0da82070896012423d91ac80930b1c02485a90b6208041fc83f309fe16f42dd802d0012034c02983d92642260c04c80c7073613b4396817a80a701242d4802d0b6208040298773058e009c16683fb036a06dc0e780f1068e13fc004817d00d201cc11780c680a70b1c01382cd009216a42d8820107f606d401681b7039e0d1c27f80090686057c9688087018e13b40344049805a01241ae805d036e0f740298087150e0eec1a180090b06031c02a82cd04aa009c16383350e4e0164034c6d501a2089c061805080b308bc06083e302710126029802d00120174063804909da12dc14583fb036e06d4078817d00d60b34163963f00d10126029802d00ba021c0048367059a0b1c0da80bd012a0fcc024802b03ae072c29b80590382562c1ec40c7801203a204ac02d00ba0b3416380bd06ce06d40db822501e200b402e80090a6e01641ec83e107a204ca02cc7ed00b1021e04a83bb068600b4043805d00120bac11782c701a20b3405e86d50dc616542c94095805a1dca043c677005a0024112829d05d61dcc25293cf0ede265424883dd068618b417181b7036a4884166805d009603c414a902d06220fe412e82c712320c3c06893e909be04e409086e280a719e40168367156206d2024c29f0ec60382016c0090092014c111819109fa157c0164053809216ac0298291011a0cbc2888481090e031c0c7872308ed014e1b3805280d3034c02cc115134d014e00482510b5601a4166804900aa0024128808b040e06d42d58ae700a6100428b874f044e01443448027122e164a029c053011606d40ab81b704a2077c14c8059017a010c96e83c7039901662d5800901160944573839905e20b1c06886e280a70024128808b036e081c0da85ab15ce16fc06b80e50ad20b341789109010e4672024c04900a6140c1db821d03720024059939f0732025422e81a506ce26441e381bf03be0a6402c83f3055d01662d580090359014e02485ab00a6016421782990522023428888c70ba6069451f40538092016421780090166054400480b30116014a024c3670091044e2578739163903de2b8815914a220b2024c1df053206dc0da8161009202341d9811301ee066c12883250aee157c0918159070e0f5a07bc11d001201240468127036e03dc0ac91e52c36048cb35411d801201240468127087a06d42b4816302c206dc094830b03a5012602481b5036e03c40ef85ab05321d4c0fc8399069a087408e92dd039a100409441f98ea603c409c804b064e0562024c1f9036a05840db80f103be0a6449e8251009204940fe40498272012c0248159255209a20e9c2c7254e09a2093c5050b19048e0db81b502c2044c09183b302c6077c102812704a2074c2ef4205838a0a640ac82b50abe15a40eb812906060f4a0fcc1b502c606dc09381590ad204a4181855f02c2077c14c8291072629f40e2820507e60e4a093c1b502c606dc13f804b025215840fc8291024e0e4c19083f3036a23540e281df053208161fc83d283f3012c528842c83bf16b401583c0822b04540d8cb5b0dbe2c420bdc2cd17921b5413c411f8ec60af2046d43d0119043e51a82750da9023610f81f9007e047c0878127040a0d940d880650e2602340e584bd0a62096ca99408d824e087c10281f9023e0024059829f262605ec1488359058a0d1c163854101a6034439884730aae0ba40ef895108b6023210fc10f023e574414784cb068d081609381b706c607e400487c883fb074c15641f9878e0f440fc836308d507e61e88127078e489c235951b070e076612d840a82f70d941329226821f05ec13281270522173c2d882010a861d2c00487c902f6049c1b281b100ca0c5c0fa93130b9e16c408781d90b1205f20ecc3e108e204aa0bdc12729c1047e004850500120a441c6805b2ba2049c1ac834706c6521c2e78041244d040e08f810305a606f2081c17b0516040c026800906120db20bdc00902f6047c367417b823e05be10181f715d9047e08f800900da040c02685091975047e169820f009a040c28493448207047c12f816f02f607ac0ec821f29a2029c1238ca319be040c5db85a7166d076608f816f04be)))) (q (q (ReplayFast.packedGroup 6 0x12048428057212e013412a826304ba01f4839907920de1f9c06a864b25760a8c96592fc8073010cb2580b6806f139411240338206081a018cf0700663c1c11783a90062038c7cf40318086089478380310067103c84b40319c2208bc019909721461e1c850803106da140c3c689430172583c83c9295012e0c1414c83930aba0732018c031212d00ce240909b0f02425a018c19f1e0d001e14c85c6800b06fc266839d067a0ef4136820c80070014001845508b236b2002ce951b62115c73a40039ce2103c6d24001832e056405188c104c2032c001825b08b6056402493db00ce24c413080cb000a001c00093a90b4a10cc86e4007a10210cc83d400190224aec0ac8261019624c4002804927b6018c2aa8067002600f402680070a924ee41d680310866436c8568033000207740a6403382b20124445827d0bc604c40c48cba806318ec0ac804927b600f489b8e71216a00e4726944b045a461413e83cf05ce58a496e88810a6a071a003c81125764a2440b815900924f6c031855500ce013c0488031226e437485a863f00660864116800705ce04fc440832b06d900c604888130fe2204495d843321b642b410c864100621f5497e814704fa2fcc062400582b201249ed80630aaa019c027848b22f6454c84890e9042e192c01c88991022205c94492bb1c9a08b413e82e71102147420b84a306da58a409f85510122001a001c0a7032e028c4608159009a0014105803722f6454c2098411011e122c1778db5100a202440586e90fde1fdc12990e900fe1adc44c82410596424418c806503ca017404280031f96024c0a9846a81270a8c0128093277e06aa03fd17b1b9243a201bc0a30ab100d628a85ce800b1e3405380a302b2065c02680af006a44dc04790b525e20bbc402880910161ba43f787f7015a420403280c121ba19a400185492abe01743c181ff00fe0b2a001c037009a072408581090746000c002823f01520a8c96540c184a60562056c6e902b24ea4afd408f84b6056201ac433015e065c05188c102b2013412d8253215a02b486d92f1006a0c6418f831d100a2024165907b0dd21fbc6e482a303ca021404793bf05ad023e0ac819703ca013405182d504fa01943f6868b0a0a4d3c04784a30aa20f9405440a782b2098405380ca815f413c2199052815b10cc3338413215a436c37582408147056400e816504c2032c05180a78342064c2a240a382b2007413080cb02ca24c41f781a1031242442bf82aa814323041f6801e813f04140838a58813b0ecc1f783d900d6552a04ac52b049a10dc8c14045845e0b94022855280e30fec100405f8406044a02dd5d727b501560d48026809712342824049834a009a016c2770059009e00e827708d60a2c97c801d00120b54025828b0682018c97c80cf015e0a2c97c801d0012012c0f4802700921b343e4404b86820a2c0f4837d009606e410e938a80970a2c97c834103d2009c045805b0502012600e800905aa096c196403b85164be2016c01d08d5009e00e8503004e136c2354027844a022c00480de8047009424e8504803b00b4024801d044a0a7c1f9829d00ba0d9c004802305160fbc1ec80e7058a11c415881a5033600ec1038763236a416c8d18fc9039206c4161804b08b5008e00e802d00920174004826501160b1c98980d30129007600e85b5009208e41b383b907fa0f7c068802d00ba0e9c2d7953104ca022c989809c803b0124045802d0056028c0cd801d0c3e008c0e0828b07de0f641f0838f00b20fe41cd80fd011a0b7c16393d080470024060801d005a0124989801f00ba02b41638055005a030432d84a5004d0076016804901824c4c00f805d06ce00740118343015a0b1c0048055008210ac046893508b63fdc069895105fe04548e0405581a6155408a895105fe116c8e04023803a03041638022804f0d9c09440238092094c01693130012034c39d401d805a012406080a32626007c015805d0012008c013805500be0104215889f097a023400e80650e260b1c0698071022a116c7e7407183360a2c1ec83e1071e170c02c83f901f5017e024802d262604aa02ac04906ce03040138023005a028c989819b003e0f741a18a87015a017c04e84c109a2094cb0a833509b2015419c88c906761d441c881cb034a1aa448486a480bf010444f84bd04a6007446480651845009e051802d003e012405380ad005a4c4c060805d06ce002493187730ede4f3c1ee805f013a13041298027057e045422d85d90769017e17180410856094c02f834a8047028c016801f004601c4056807f86861dca038c0c101460284024802d003e008c989836700120274020842b097a132c013809f24c60124354833b069601fc3024027805a0e241c0839507fa1dbc39481c6804703041b3802301b24b1a011c049018200b4989802b0012018c9008059015a0d0c1f7815301ce0a2c1f0838f07f20e6c011892500e20104215808d004e0322011c45b0045009e28995ea8047009c36f80228183099402440a787c211c2051c0090a0902762aa80d90aa1021ea3e8f77146a021a04cc2ff0455025608a8472810f1dbc094405385e23f32025c0a309860ebc053871101fe04f4685404986ce01240168053036a1c2c0ac81b70096021c98f82c704d2092c09440878cbe053c046945880a700b402e804900a6) (q (ReplayFast.packedGroup 6 0x1dc10a813301a6004c007817f00b60994130806305fe012a03bc07700da12c2031c01f02fe03fa014c06d02fe016c00f8bd105ce0d3c04f873d0ea6412c133906505fe03fa00fc0b30136004c1f7801100520b9c0bf8089245e16d402b80e100c612244e1801f006a04242c2954f059a0d6c0aa85808053026c014409d87b20b1c285409b81aa02ca014c01307de0f640e0817f01460a4401483b306c2096caa2805d013a054c288832f009e00ac04d80e880bb024401580e08053028c00983d900220a041f785b502fe01740708089091248bc2a181f5006a0424aa782cd06b600a202ec0130b6a028c1ec801105020fbc0bf893102a60b341ad80fb0053048406d802900b9028e05180b380260f640bf80d08147004c1ec801105020fbc2da817f01124bb405982cd06c203ec05180f30b02163c26140b380260f640088281059a02ae00985b50ea6004407d812101b6017c7eb40a3802616d4008815480df1224070406383ea153c32384d2803301a44ed4013837a018c037807b04e6004c00c817f0262028c06580cd0a11028e6dc83c50a1e24341b48f2880df004c00c817f037a36e42498157019624341b481190ab623043b980d30b0a446408f911480c7004c03184930379018e10780cb002605ac0d94019841e01b45db820f0366037c0de816708f2004c05183bf0a1e49cca9380b30422045c0a4801900c6156c0df879703460cc405588c100de13ccac1810513e2052c4b8406f8ee6018c1a081010a0e01bc08f885881570cc41088117029202ac4e9894b01ea033200cc0ab0b0a09cc00c89d3129603d621f828914aa13ea059c1bd0026156c06c40a382fe028c9978167037e1e5c0d1817f24e6305405995a32c1603d435f84a101d1028e0b6855b014602ccb10834082db083c0bf820316722c5c13d858f02da1cf446082d913ed05b6101817f16722c5c13d85f70ec60d3c39e834906d6540a0b3c1bd041e059c0b5c55b23f603620b3c06d176d010e1048042823b0474407406d83e201b40fb8a61003a059a036c11103b607dc0368cba82cf076c0fb846b022232ea0b2c009042a2b1a0b1c2310815025604a91410a56115c8ad41618abe057c0b64103893e03a207cc797019501ce07c818e80af040c03940238046015a087c103021d014e0818052810f040c043411f8206047a038c02300e1057e011832482b7040c0c841578206059a0aac103037502de08180b68193040c06441538046084a0a8c1031599053e0818924829b008caf2414b820605aa05dc1030175051e01184aa80a3040c0284145804615f20a1c10303610506081802305a104fe08184f48267040c174412f804608da095c1030529049e011852e8247008c27f41218206060a08ec0230a610456011956e8227008c1b9410b80464c82084c1031eed041e0818344820b008c94741018206008c97540ff82064b9a07ec0230add03ee08186d481d3008c2e140d38206034a073c0230401039601181fa80c7008c031806503cd035e01180d681c3008c15840df82061f2424940d982060b5206bc7790e16079a026c15d0099035601184ec81a30b1c53140158046040c10981e10029032e08187c88173008c18a40478046011c26280b880bb040c02e40c983460882062c29110ad030e00e87e48183040c07340b7803a0f6a051c0a314d902ce0519400815f007468f4049809220ba056c1a30cf9009e01381ae8153040c5ad4009801202ca036c01d00d9029e015847c8147056c281409780460a440348535213901ce173801d026a1d4c04b81010146080c08980728147025c1018b62812f080c04b8b4b05ce044c1d58b610f4e23443ee86af0baa0d3c3a980a3165652b40ca8a2c81470d6c16686d52245025e39f810505ce1d4c00e813500e7163c830405d8daa06ec7c840238046003c1458299004605bc018404d804e06d2011c299004601741a940238516008c65d402f809a12040f94025805e062c0c38f7080470a2c009c20f2689000e148808d05321444197802b012e028c03980030b86008c1288025002609c450d402581e24a8c012809b07b1008e28882910532170c078804d014e286c01140a7809a0a6452883cb04da10a2001c073012e028c197804d011a07044f4946b014e093c00140a785220a64046825106da4cac03882ed1b5a06846ce4073812e028c197804d05320e4c288829103ea11943a680a7038a070c2e08025143601cc9e986250cee148400184eb00e20f52053c02b07660a442e184bd07aa0fc417d814a81470cbc026808d274604bc0e081f5083e078204bc32f0056144414c83b305220d541ee82db012e277c5d2812f07a9025e0e283d28127144c299876f0cee0562048c3b307b20164902408f89060f02042c77300ff094c4a4407d8472222203bc077006200740c0807d028a050c1018ae5010207445d88db903d62e4203ec0190406050203bc01d02ee00c43b982d3058e034c0f7909e80cf027c19140578e5658841bd8174800b0a2c002404f8112020c012404ba0c6064c88d40438206349201ec28b02e100de08182ea806300740b2402f80623c1c84b802f21361e341309078806301dc1d4802f213600dc84780770062056484b827f0f0e4282017c037211e01340258f07006e423c0268505212e067c1b6801d006e423c243907d005e) (ReplayFast.packedGroup 6 0x2600580070006054400c952315662ab4143800f1531000600380030016005c117800102620dd2000c0070016000400b822f02220d0c00482451182035c3b980c701310006001800b002a007400b822f007e05441a180550012053c06b8773018e00040d391d3097a010408e401d800e000c00b822f08b6119c0b288c080373f2c0718f668033001c0cd80cb01cd005e005819b058900560e0800b800e00b40054013805e031a008c00701f2029a007c55b06e9002e001806d14f1001e0368003000e0f640054007858e000c007801d06da001c060838f07f600c40e0952307de005401f83e102161cac05b8a6302be058403c840129fa177a007c00300da002e00e8a78800f000c00e80d506d9000e036800b0026001c22e801702fe280c0918003002228f4007829117a2163c0128bff01f6014a001c0030023066c007400380260b3400b8007141a004c091845d0006015c05e83610155000e00983d90382048c00b80071406283414880e101ce00ac1fb80030022172400c80e880230a4400983e1001605fc2dc85110225000e015829100260f8408a81c10016005c0bf8003131e044c70b945f0db1002e0058291001f001c00b801300e22832005c013001616d40078753000e005c008801b003e06740c2401f8026001c22e805e80371d4c009800708ba005c02f826a80230d6c009400b8016004c007835b00da2f442c78007208e01b4009800708ba15d2007c013000e0ecc1aa838b05b602fc00880128017004c19f800b001e004611c8ad2801f0b6c00983b3000e03aa005c06d069e004c003845d0135001e003800f02dd001e00980070472005c0bf81c100220f641f7806b0036008409a922f01c202e4005802b012e033c20680c5053e0b0c0148763003d00a622580928043004c1f780f107b201ac008817f004205e4014805d0e564bb2014c2c70025008600983ef07b201ac008801702fe000c976800b11f1007e07d801300220554076401b80260fbc008817f003e006c976401f803e00fc00983ef01e20f64035801702fe000c0488178803f004c008817f07de48bc00dc00b0139001e003817f028e003e0078012800f004c0078145000e006c009835502fe575c96483ef00ed006e0a2802100260eccabd800702fe575c9b680250072006c00f80c900ee4f3c061401b896e006a012c2cd0025008600983b32af6001c00d817f07da0b340a295d700724db425b801f80da005c5ff805101f63e6c76a818d1f61001e003801b80f609cc00b8f70800f051400983b302fe575c003801b2af62b4c951401b82fe575c0098355254607041ec83e1014e01640104007800e009400bc017006a007c0238029011205fc9aa8135026e06e40a683c0802f004c007801306c20ecc01a8029003e011c044801b07da05fc02492ed2c020b7400b805b029a03f46f6830f087a191c242910d00661dc40958044806b011c009801b006a0d8412d8312803f01b400f804717a2004c00d83ed0142003c025804f04062b8c26e8af6809f0ecc17980768097004c00f800f008e006c0bf831b04c204d41d9805b00ed011e00d8029008e00a4041801b003e05fc025831b01e24a8c23b872f083a11fc02784d28097012c070405b85b62f4c4a4404b80da00a4246801b0026007c244847700ee0d6c09480a10b0a08bc1f682cd010a021c0288b99069e444a023c9c301c100d6036801308ba007c5e8858f00360fb40bf81d500ce418200dc06d008e00a401a804b0e46007c009817f06c2016c031874d00d2013c00d811b05ba1c6cab0816301f60192027c5110522020c0448199009e01bc19d8249020501be21e876d02e6174a034c12d08b9018e009800f0096016c946865d0026011c0148a51071602240bf92ed00fd016e0368013008e0ecc025801f00fa08e40568bd1058e163c09991d0808f00a401a804b0026016c1488511008e02242e780630472004c007817f006a00a4009804b00b624d439182910a22022402385cf0ee20d6c1ee922f112e094c1994063805205fc2d98127245e053201ac04b006a12640918012808f12249ba823901c900d6036802900c6004c025877307ba1c8c00f817f00fa0b6c3a6835527ee25242ce831b0036070c28a80350e3611740b180b1021e011c032cbff00a203ca031c01300961dcc391805b00c64fdc4a440638026012c02d8773003e0c6c2c4405baa4201d2025c01f002605fc025807707ba016c2ce82e106b6094c19a405b80b6004c00f804b00ee101c091875280b7004c00f804b00ee0a4402d840700c606fc040845d073201a4070802b0a6a14940744063803e05ba02dc029003e05fc2ce831b00de00d2025c0290096134c24180e0809700a400f817f0096016c19b848300e615c202dc04b00521d4c02d857113aa023a02dc013003e05fc03292a525460762025c01300961d4c203816900260d541d9800f04b60124a07404b8052004c04083a7066e19542418571031e05a439280490b121d52014c01f002605fc166826104a6099402583dd00524b3c19c96150476085409487532a420e9c2028106805301b4025817f04b6004c007801f00c608543b6805b071601d41f680290137080c57140758ea61fe41dc82390275018e009801f02fe0b1c11d807500da007c00982c7026609841d0404b80da004c0bf801f058e))) (q (ReplayFast.packedGroup 4 0x36000800b009a000a004c0010006057400540078002000ca8b800a800300040038043000a02a2000c0070006002c0048005048a003c065877302822304009808b00322cdc06080010076003409e821b16a90006000800502863dec06e80e3002d006600480050002000c00388c102821dcc1228013001e082468a80a5003215ec05780030016001c00080050116050406580c1001a04fc06c8fdd1ef60f0c4a185af052e037499d9038801b002c00180090022005404683e7021a12cc0068125083e0acc2a187ab26d100660048001000a001c3b98245041234540528fd301760b0405e40138006004c04c4017a0723f74395932c801f001c004877311821d8c001800b000a0f448eb857b01de02ba004c0030686002a002c11100070004001836c8003002c00a8019002e08bc01f8001000a0d0c004800f2a2e05740f69613099e056c01180f6801f002c00b8005000208bc06b800b000e0d0c3b98111048a031c0304009800e002c00283430222000400b822f001209143b980d70129002600580050222000400c8017045e00fc0cd88d702ba07b402684cf0b7200f41b2812e800b002c0018007002e08bc000803f001223043b180d7001e02540028374801f001c001800b002e08bc004815105fe230422d80d7000200dc0ac84cd0035) (q (ReplayFast.packedGroup 1 0xc1b2800c8003004c007800b000a04e40078007002200240008015001602d2009c009004e000a005c009007a002a007c0072c42000400196130015) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34878 : (runProg 6 (evenMask 217) (s34878,get4 s34878 0) p34878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34878 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7129,(R u1 Z5 1)⟩,⟨(R u16 Z787 16),Z4563,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5443,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6216,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3724,(R Z7363 u108 108),Z176⟩,⟨Z1102,Z4933,Z1102,Z1102⟩,⟨Z1850,Z5566,Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,(R (R Z4091 u39 39) u103 103),Z7699,Z471⟩,⟨Z1345,(R (R Z5094 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2073,(R (R Z5681 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2868,Z6775,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z566 16),Z4247,(R Z7779 u108 108),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5223,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),Z5843,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R Z6882 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7151 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3793,(R Z7396 u64 64),Z247⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5599,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6648 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z498,Z4136,(R Z7722 u64 64),Z498⟩,⟨Z1375,Z5123,Z1375,Z1375⟩,⟨Z2151,(R (R Z5726 u39 39) u103 103),Z2151,Z2151⟩,⟨(R u88 Z2886 88),(R Z6817 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z584 16),Z4378,(R Z7800 u108 108),(R u16 Z584 16)⟩,⟨(R u29 Z1502 29),Z5245,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z5990,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6951,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R Z7172 u64 64),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4650,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1811,Z5504,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3861,Z7542,Z300⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5021 u39 39) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1954,(R (R Z5625 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2771,(R Z6700 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z518,Z4175,Z7739,Z518⟩,⟨Z1414,Z5148,Z1414,Z1414⟩,⟨(R Z2185 u108 108),(R (R Z5763 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2978,Z6844,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4455,(R Z7819 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5266,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3305,Z7007,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7275 u108 108),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4913 u39 39) u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1828,Z5538,Z1828,Z1828⟩,⟨Z2574,(R Z6544 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3884,Z7602,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1292 93),Z5059,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6738,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,Z4215,Z7756,Z547⟩,⟨(R u84 Z1450 84),Z5174,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,Z5797,Z2231,Z2231⟩,⟨(R u60 Z3003 60),Z6860,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z750,(R (R Z4524 u39 39) u103 103),(R Z7841 u64 64),Z750⟩,⟨(R u93 Z1582 93),Z5296,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6128,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,(R Z7036 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7134,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4575,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,(R Z6268 u108 108),Z2469,Z2469⟩⟩,⟨⟨(R u84 Z183 84),Z3738,Z7371,(R u84 Z183 84)⟩,⟨(R Z1118 u24 24),Z4956,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,⟨Z2628,(R Z6604 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z480,Z4106,Z7707,Z480⟩,⟨Z1352,Z5100,Z1352,Z1352⟩,⟨(R (R Z2081 u72 72) u103 103),Z5693,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2873 88),Z6796,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z571 16),Z4332,Z7783,(R u16 Z571 16)⟩,⟨(R u93 Z1490 93),Z5228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),Z5855,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),Z6896,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R Z7156 u108 108),(R u1 Z36 1)⟩,⟨(R Z904 u20 20),(R (R Z4626 u39 39) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1761,(R (R Z5481 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z272,Z3813,(R Z7515 u108 108),Z272⟩,⟨(R Z1169 u24 24),Z4991,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5604,Z1936,Z1936⟩,⟨Z2731,Z6660,Z2731,Z2731⟩⟩,⟨⟨Z502,Z4148,Z7727,Z502⟩,⟨Z1389,(R (R Z5130 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2159,Z5732,Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z6832 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,Z4395,Z7804,Z599⟩,⟨(R u29 Z1506 29),Z5251,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z5998,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6969,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7243,(R u65 Z69 65)⟩,⟨Z979,Z4666,Z979,Z979⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6508 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3868,(R Z7546 u108 108),Z343⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5030 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1961,(R (R Z5630 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2777,(R Z6709 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z530,Z4184,Z7743,Z530⟩,⟨(R u60 Z1420 60),(R (R Z5157 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z682 16),Z4475,(R Z7824 u108 108),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),Z5279,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6030,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7014,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7286 u64 64),(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),Z4917,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,Z5546,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4054,(R Z7612 u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1309,Z5063,Z1309,Z1309⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨(R (R Z2837 u103 103) u127 127),Z6745,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z554,(R (R Z4222 u39 39) u103 103),(R Z7762 u64 64),Z554⟩,⟨(R Z1462 u124 124),Z5188,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨(R u63 Z3018 63),(R Z6864 u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z773 u80 80),Z4531,Z7846,(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),Z5305,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2363 109),(R Z6144 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3355,(R Z7088 u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7138 u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4584,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1723,Z5462,Z1723,Z1723⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6292 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7377 u108 108),(R u1 Z195 1)⟩,⟨(R u88 Z1124 88),Z4962,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1866 u108 108),Z5582,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2660,Z6612,Z2660,Z2660⟩⟩,⟨⟨Z486,Z4122,(R Z7712 u108 108),Z486⟩,⟨Z1356,(R (R Z5107 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5712,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,Z6804,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z576 16),Z4347,(R Z7790 u64 64),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),Z5235,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2261 60),Z5962,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6912,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7162 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z920 84),(R (R Z4631 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1773,(R (R Z5486 u39 39) u103 103),Z1773,Z1773⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3827,(R Z7530 u64 64),Z290⟩,⟨(R Z1173 u24 24),Z4997,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5612,Z1945,Z1945⟩,⟨Z2749,Z6674,Z2749,Z2749⟩⟩,⟨⟨Z506,Z4156,(R Z7731 u64 64),Z506⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨Z2170,Z5741,Z2170,Z2170⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4427,Z7810,(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z5256,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6006,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z6987,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7251,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4695,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,(R Z7566 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1242 88),Z5036,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1966,Z5636,Z1966,Z1966⟩,⟨Z2782,Z6723,Z2782,Z2782⟩⟩,⟨⟨Z536,Z4198,(R Z7747 u64 64),Z536⟩,⟨(R u60 Z1432 60),Z5161,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,Z5781,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z6852,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4491,(R (R Z7829 u64 64) u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6068,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3316 u124 124),(R Z7019 u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7323,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4924,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z5552,Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R Z6574 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4070,Z7688,(R u65 Z434 65)⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨(R u8 Z2046 8),Z5667,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2841,Z6753,Z2841,Z2841⟩⟩,⟨⟨Z558,Z4227,Z7770,Z558⟩,⟨(R u29 Z1471 29),Z5212,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2239 u108 108),(R (R Z5819 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6868 u64 64) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4538,(R Z7852 u64 64),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1639,Z5426,Z1639,Z1639⟩,⟨(R u45 Z2383 45),Z6156,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,Z7118,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7146,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7386,(R u65 Z232 65)⟩,⟨(R u88 Z1134 88),(R (R Z4971 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u84 Z2673 84),(R Z6634 u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z492,Z4131,(R Z7716 u108 108),Z492⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2882 88),Z6810,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z580,Z4356,(R Z7796 u64 64),Z580⟩,⟨(R u93 Z1498 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6925 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7168,(R u1 Z45 1)⟩,⟨Z936,(R (R Z4636 u39 39) u103 103),Z936,Z936⟩,⟨Z1789,Z5494,Z1789,Z1789⟩,⟨Z2522,(R Z6424 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z7538 u64 64),(R Z295 u72 72)⟩,⟨(R u88 Z1184 88),Z5010,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1949,Z5618,Z1949,Z1949⟩,⟨Z2762,Z6682,Z2762,Z2762⟩⟩,⟨⟨Z510,Z4163,Z7735,Z510⟩,⟨Z1410,Z5141,Z1410,Z1410⟩,⟨Z2180,Z5757,Z2180,Z2180⟩,⟨(R u60 Z2959 60),Z6840,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z618,Z4442,Z7815,Z618⟩,⟨(R u93 Z1530 93),Z5261,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6995,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,Z7267,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4904,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1824,Z5533,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3880,Z7589,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1255 29),Z5047,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5648,Z1971,Z1971⟩,⟨Z2786,Z6728,Z2786,Z2786⟩⟩,⟨⟨Z543,Z4207,(R Z7751 u108 108),Z543⟩,⟨Z1442,(R (R Z5167 u39 39) u103 103),Z1442,Z1442⟩,⟨Z2214,(R (R Z5791 u39 39) u103 103),Z2214,Z2214⟩,⟨(R Z2998 u124 124),(R Z6856 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z722,Z4518,Z7834,Z722⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5290 u39 39) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2339 45),Z6082,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3716,(R Z7352 u64 64),(R u8 Z154 8)⟩,⟨(R u93 Z1088 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1840,(R (R Z5560 u39 39) u103 103),Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4080,Z7692,(R u65 Z447 65)⟩,⟨Z1336,Z5088,Z1336,Z1336⟩,⟨(R u8 Z2050 8),Z5673,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6766,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z562,Z4238,(R Z7775 u64 64),Z562⟩,⟨(R u29 Z1477 29),Z5216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,(R (R Z5826 u39 39) u103 103),Z2244,Z2244⟩,⟨(R Z3051 u127 127),(R Z6877 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),Z4556,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1647 88),Z5436,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),Z6200,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,Z7125,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7130 u108 108),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4564,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6228,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z177 84),Z3733,Z7364,(R u84 Z177 84)⟩,⟨Z1114,Z4935,Z1114,Z1114⟩,⟨Z1851,Z5567,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6600 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,(R (R Z4092 u39 39) u103 103),(R Z7704 u64 64),Z472⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5682 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u88 Z2870 88),Z6776,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z567,Z4248,(R Z7780 u108 108),Z567⟩,⟨(R u93 Z1487 93),Z5224,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,Z5845,Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R Z6883 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z7152 u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6376 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3794,(R Z7397 u64 64),(R u8 Z261 8)⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨Z1924,(R (R Z5600 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z499,Z4143,Z7724,Z499⟩,⟨Z1380,Z5125,Z1380,Z1380⟩,⟨Z2156,(R (R Z5727 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6829,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z585,(R (R Z4390 u39 39) u103 103),(R Z7801 u108 108),Z585⟩,⟨(R u29 Z1503 29),Z5247,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z5992,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6952 u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7181 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4651,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1812 u103 103),Z5510,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z6448 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3863,Z7543,(R u8 Z308 8)⟩,⟨(R u88 Z1229 88),Z5025,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,(R (R Z5626 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2772,Z6704,Z2772,Z2772⟩⟩,⟨⟨Z519,Z4176,(R Z7740 u64 64),Z519⟩,⟨Z1416,(R (R Z5149 u39 39) u103 103),Z1416,Z1416⟩,⟨(R Z2186 u108 108),(R (R Z5764 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2979,Z6845,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4462,(R Z7820 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R Z6025 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,(R Z7009 u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,Z7279,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4914,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1829,Z5540,Z1829,Z1829⟩,⟨Z2575,Z6546,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3885,(R Z7605 u108 108),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1293 93),Z5060,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6741 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z548,Z4218,Z7757,Z548⟩,⟨Z1451,Z5176,Z1451,Z1451⟩,⟨Z2232,Z5798,Z2232,Z2232⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6861,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z767,Z4526,(R Z7842 u64 64),Z767⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6132,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3341,Z7060,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7135,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4576,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5456 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6272,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z187 84),Z3739,Z7373,(R u84 Z187 84)⟩,⟨(R Z1119 u24 24),(R (R Z4958 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z5573,Z1860,Z1860⟩,⟨(R u60 Z2639 60),Z6606,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z482,Z4107,Z7708,Z482⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z5694,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2875 88),Z6797,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z572 16),Z4336,Z7785,(R u16 Z572 16)⟩,⟨(R u93 Z1491 93),Z5229,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2256 60),Z5864,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z6897,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7157 u64 64) u108 108),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R (R Z4627 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,(R (R Z5482 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3823,Z7523,Z281⟩,⟨(R Z1170 u24 24),Z4992,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨Z503,Z4151,Z7728,Z503⟩,⟨Z1395,Z5131,Z1395,Z1395⟩,⟨Z2160,Z5733,Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z6833,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,Z4408,Z7805,Z605⟩,⟨(R u29 Z1507 29),Z5252,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3197,Z6982,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7245,(R u65 Z70 65)⟩,⟨Z988,Z4667,Z988,Z988⟩,⟨(R Z1817 u103 103),Z5522,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6512,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3873,Z7552,(R Z347 u72 72)⟩,⟨(R u88 Z1236 88),(R (R Z5031 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1962,Z5632,Z1962,Z1962⟩,⟨Z2778,(R Z6712 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z531,Z4194,Z7744,Z531⟩,⟨(R u60 Z1423 60),Z5158,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2197,Z5772,Z2197,Z2197⟩,⟨Z2991,(R Z6849 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z696,(R (R Z4482 u39 39) u103 103),(R Z7825 u108 108),Z696⟩,⟨(R u29 Z1555 29),Z5280,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7016 u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7291 u64 64),(R u65 Z125 65)⟩,⟨Z1042,Z4919,Z1042,Z1042⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6564,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4055,Z7625,(R (R u8 Z376 8) u24 24)⟩,⟨Z1310,Z5064,Z1310,Z1310⟩,⟨(R u8 Z2043 8),(R (R Z5664 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6746,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4223 u39 39) u103 103),(R Z7767 u64 64),Z555⟩,⟨(R u29 Z1468 29),Z5209,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),Z5809,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,(R Z6865 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z774 u80 80),Z4532,(R Z7847 u64 64),(R Z774 u80 80)⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u109 Z2364 109),Z6148,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3357,Z7097,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7139,(R u65 Z24 65)⟩,⟨(R u16 Z796 16),(R (R Z4591 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R Z2485 u80 80),Z6352,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7379 u108 108),(R u65 Z221 65)⟩,⟨Z1131,Z4964,Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5587,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2664 84),Z6613,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z488,Z4123,(R Z7713 u108 108),Z488⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5713,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2879 88),(R Z6805 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z577 16),Z4351,Z7792,(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),Z5236,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2262 60),Z5964,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6914,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7165,(R u1 Z42 1)⟩,⟨(R u84 Z923 84),(R (R Z4632 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1774,Z5488,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3829,Z7531,Z291⟩,⟨(R u88 Z1177 88),(R (R Z5004 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1946,Z5613,Z1946,Z1946⟩,⟨Z2750,Z6676,Z2750,Z2750⟩⟩,⟨⟨Z507,(R (R Z4158 u39 39) u103 103),(R Z7732 u64 64),Z507⟩,⟨Z1407,Z5138,Z1407,Z1407⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R u60 Z2950 60),Z6837,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4435,(R Z7811 u64 64),(R Z615 u108 108)⟩,⟨(R u93 Z1527 93),Z5258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z6992,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7258 u108 108),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4703,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3877,Z7579,(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5038,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1967,Z5638,Z1967,Z1967⟩,⟨Z2783,(R Z6724 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z539,Z4200,(R Z7748 u108 108),Z539⟩,⟨(R Z1434 u20 20),Z5163,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2210,Z5784,Z2210,Z2210⟩,⟨(R Z2995 u124 124),Z6853,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4492,(R Z7830 u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R Z6074 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R Z7020 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7331 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4926,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5554,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6576 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4074,Z7689,(R u65 Z440 65)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨Z2843,(R Z6757 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z559,Z4230,Z7772,Z559⟩,⟨(R u29 Z1473 29),Z5213,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2240 u108 108),(R (R Z5821 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6872,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z780 16),Z4539,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1641 88),Z5432,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6168 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3395,Z7120,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7148,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4599,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5469,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7387 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1135 88),Z4972,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),(R Z6636 u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z495,Z4132,Z7719,Z495⟩,⟨Z1365,(R (R Z5119 u39 39) u103 103),Z1365,Z1365⟩,⟨Z2133,Z5721,Z2133,Z2133⟩,⟨Z2883,(R Z6811 u108 108),Z2883,Z2883⟩⟩,⟨⟨Z581,Z4363,(R Z7797 u108 108),Z581⟩,⟨(R u93 Z1499 93),Z5240,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),Z5980,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6927,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7169 u64 64),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4642 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),Z5495,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3858,(R Z7539 u108 108),(R Z296 u72 72)⟩,⟨Z1186,(R (R Z5013 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1950,Z5619,Z1950,Z1950⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z511,Z4167,Z7736,Z511⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨Z2182,Z5759,Z2182,Z2182⟩,⟨(R u60 Z2961 60),(R Z6841 u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4444,(R Z7816 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5262,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6018,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7001,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7270,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4906,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1825,(R (R Z5534 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R Z7590 u108 108),(R u8 Z357 8)⟩,⟨(R u93 Z1281 93),Z5049,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5653,Z1972,Z1972⟩,⟨Z2787,Z6729,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4210,(R Z7752 u108 108),Z544⟩,⟨(R u84 Z1444 84),(R (R Z5168 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2215,(R (R Z5792 u39 39) u103 103),Z2215,Z2215⟩,⟨Z2999,Z6857,Z2999,Z2999⟩⟩,⟨⟨Z724,Z4519,Z7835,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5292,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,(R Z7030 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3718,(R Z7355 u108 108),(R u8 Z159 8)⟩,⟨Z1091,Z4930,Z1091,Z1091⟩,⟨Z1845,(R (R Z5561 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4083,(R Z7696 u64 64),(R u65 Z452 65)⟩,⟨Z1337,Z5089,Z1337,Z1337⟩,⟨Z2067,Z5674,Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),Z6770,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z563,Z4239,(R Z7776 u108 108),Z563⟩,⟨(R (R u29 Z1483 29) u61 61),Z5217,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2245 60),(R (R Z5828 u39 39) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),Z6879,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4558 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1650 88),Z5438,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6208 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3427,Z7126,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7131,(R u1 Z12 1)⟩,⟨(R u16 Z789 16),Z4567,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2453 16),Z6244,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u84 Z181 84),Z3735,(R Z7369 u64 64),(R u84 Z181 84)⟩,⟨(R Z1116 u24 24),Z4953,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z5568,Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R Z6601 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z4095,(R Z7705 u108 108),Z475⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5683 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2871,Z6777,Z2871,Z2871⟩⟩,⟨⟨Z569,Z4326,(R (R Z7781 u64 64) u108 108),Z569⟩,⟨(R u93 Z1488 93),Z5226,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2252 60),Z5848,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),Z6890,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R Z7154 u108 108),(R u65 Z34 65)⟩,⟨Z883,Z4616,Z883,Z883⟩,⟨Z1759,Z5476,Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3799,Z7493,(R u8 Z262 8)⟩,⟨Z1161,(R (R Z4983 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6654,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z4146,Z7725,Z500⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2157,(R (R Z5728 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z6830,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,(R (R Z4391 u39 39) u103 103),(R (R Z7802 u64 64) u108 108),Z593⟩,⟨(R u29 Z1504 29),Z5249,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5994,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6957,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,Z7207,(R u65 Z67 65)⟩,⟨(R u84 Z970 84),Z4655,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1813 u103 103),(R (R Z5513 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z6496,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3864,Z7544,(R Z326 u39 39)⟩,⟨(R u88 Z1231 88),Z5027,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1957,(R (R Z5627 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2774,(R Z6705 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z522,Z4182,(R Z7741 u108 108),Z522⟩,⟨(R u60 Z1417 60),Z5153,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,(R (R Z5766 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2982,Z6846,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4471,(R Z7821 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,(R Z6026 u64 64),Z2329,Z2329⟩,⟨Z3310,Z7010,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7280,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4915,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1830,(R (R Z5543 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6548,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,Z7606,(R u8 Z366 8)⟩,⟨Z1304,Z5061,Z1304,Z1304⟩,⟨Z2030,Z5658,Z2030,Z2030⟩,⟨(R Z2835 u127 127),Z6743,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z550,Z4219,(R Z7758 u64 64),Z550⟩,⟨(R u84 Z1453 84),Z5179,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2233,Z5800,Z2233,Z2233⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6862 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z771 u80 80),Z4527,Z7844,(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z5299,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7066,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7136 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z793 16),Z4582,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u108 108),Z6274,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3756,Z7375,(R Z189 u72 72)⟩,⟨(R Z1121 u24 24),Z4959,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z5577,Z1863,Z1863⟩,⟨(R u60 Z2645 60),Z6608,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z483,Z4114,Z7709,Z483⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u88 Z2876 88),Z6798,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z573,(R (R Z4339 u39 39) u103 103),(R Z7786 u64 64),Z573⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2257,Z5954,Z2257,Z2257⟩,⟨(R u60 Z3072 60),Z6907,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7160,(R u1 Z38 1)⟩,⟨(R Z907 u20 20),(R (R Z4628 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,(R (R Z5483 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3825,(R Z7524 u108 108),Z282⟩,⟨(R Z1171 u24 24),(R (R Z4994 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5608,Z1940,Z1940⟩,⟨Z2743,Z6668,Z2743,Z2743⟩⟩,⟨⟨Z504,Z4152,(R Z7729 u64 64),Z504⟩,⟨Z1396,Z5132,Z1396,Z1396⟩,⟨Z2161,Z5734,Z2161,Z2161⟩,⟨(R u113 Z2939 113),Z6834,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,Z7806,(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),(R Z6002 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,Z6984,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7248,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4679,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1818,(R (R Z5524 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3874,Z7559,(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5032 u39 39) u103 103),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1963,Z5633,Z1963,Z1963⟩,⟨Z2780,Z6720,Z2780,Z2780⟩⟩,⟨⟨Z533,Z4195,Z7745,Z533⟩,⟨(R u60 Z1426 60),Z5159,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨Z2992,Z6850,Z2992,Z2992⟩⟩,⟨⟨Z714,(R (R Z4483 u39 39) u103 103),(R (R Z7826 u64 64) u108 108),Z714⟩,⟨(R u29 Z1556 29),Z5281,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6052,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3314 u127 127),(R Z7017 u108 108),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,Z7312,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z6568 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z4056,(R Z7626 u64 64),Z406⟩,⟨Z1315,(R (R Z5065 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2044,Z5665,Z2044,Z2044⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6747 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4224 u39 39) u103 103),(R Z7768 u64 64),Z556⟩,⟨(R u29 Z1469 29),Z5210,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2237 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R Z6866 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z776,Z4534,(R Z7848 u64 64),Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5423 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2365 109),Z6150,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,(R Z7100 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7143,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4592 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1736,(R (R Z5465 u39 39) u103 103),Z1736,Z1736⟩,⟨(R (R Z2486 u80 80) u108 108),Z6360,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7381 u108 108),(R u65 Z226 65)⟩,⟨(R u88 Z1132 88),Z4967,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1869 u108 108),Z5588,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2667 84),(R Z6630 u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z489,Z4124,(R Z7714 u108 108),Z489⟩,⟨Z1358,Z5113,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,Z6808,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z578 16),Z4354,(R Z7793 u64 64),(R u16 Z578 16)⟩,⟨(R u93 Z1496 93),Z5237,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5966,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6915,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7166 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z924 84),(R (R Z4634 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1787 u39 39),Z5489,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3830,(R Z7532 u108 108),Z293⟩,⟨(R u88 Z1180 88),Z5005,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,Z5615,Z1947,Z1947⟩,⟨Z2754,Z6678,Z2754,Z2754⟩⟩,⟨⟨Z508,(R (R Z4159 u39 39) u103 103),Z7733,Z508⟩,⟨Z1408,Z5139,Z1408,Z1408⟩,⟨Z2172,Z5748,Z2172,Z2172⟩,⟨Z2952,(R Z6838 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4439 u39 39) u103 103),Z7813,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6010,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6993,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7259,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4715,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6528,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3878,(R Z7581 u108 108),(R Z352 u103 103)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5042,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1968,Z5643,Z1968,Z1968⟩,⟨Z2784,Z6726,Z2784,Z2784⟩⟩,⟨⟨Z541,Z4202,(R Z7749 u108 108),Z541⟩,⟨Z1440,(R (R Z5165 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2211,(R (R Z5789 u39 39) u103 103),Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z6854,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4499,(R (R Z7831 u64 64) u108 108),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5287 u39 39) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2337 45),(R Z6076 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R Z7346 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4927,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5557,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4078,(R Z7690 u108 108),(R u65 Z441 65)⟩,⟨Z1329,Z5069,Z1329,Z1329⟩,⟨(R u8 Z2048 8),Z5670,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2846,Z6759,Z2846,Z2846⟩⟩,⟨⟨Z560,Z4231,Z7773,Z560⟩,⟨(R u29 Z1474 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,(R (R Z5823 u39 39) u103 103),Z2241,Z2241⟩,⟨(R Z3049 u124 124),(R Z6873 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4547,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1643 88),Z5433,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2386 45),Z6184,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,(R Z7121 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,Z7149,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z5471,Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6368,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7390,(R u65 Z239 65)⟩,⟨(R u88 Z1137 88),Z4974,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6640 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,Z4134,Z7720,Z496⟩,⟨Z1368,Z5120,Z1368,Z1368⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R u88 Z2884 88),Z6815,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z582 16),Z4364,(R Z7798 u108 108),(R u16 Z582 16)⟩,⟨Z1500,Z5242,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z5986,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,Z6930,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,Z7170,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R (R Z4643 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,Z5499,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3859,Z7540,(R Z297 u72 72)⟩,⟨Z1193,Z5016,Z1193,Z1193⟩,⟨Z1951,Z5621,Z1951,Z1951⟩,⟨Z2768,(R Z6688 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z512,Z4170,Z7737,Z512⟩,⟨Z1412,Z5144,Z1412,Z1412⟩,⟨(R Z2183 u108 108),(R (R Z5761 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2962 60),Z6842,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4447,(R Z7817 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5263,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6020,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7002 u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z7272 u108 108),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4910,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1826,Z5535,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6540,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3882,(R Z7598 u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1286 93),Z5052,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5654,Z1973,Z1973⟩,⟨(R u63 Z2792 63),Z6735,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z545,Z4211,(R (R Z7753 u64 64) u108 108),Z545⟩,⟨Z1445,(R (R Z5170 u39 39) u103 103),Z1445,Z1445⟩,⟨Z2229,(R (R Z5794 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6858,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4522 u39 39) u103 103),(R Z7836 u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1580 93),Z5293,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,Z7032,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3719,(R Z7361 u64 64),(R Z165 u20 20)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1847,(R (R Z5562 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z4086,Z7697,Z455⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨Z2068,Z5675,Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),Z6771,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4240,(R Z7777 u108 108),Z564⟩,⟨(R u93 Z1484 93),Z5218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,(R (R Z5830 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u60 Z3055 60),(R Z6880 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4559 u39 39) u103 103),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1655 u80 80),Z5439,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),Z6212,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R Z7127 u64 64),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7133,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z4574,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),Z6252,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z182,Z3737,(R Z7370 u108 108),Z182⟩,⟨(R Z1117 u24 24),Z4954,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z5570,Z1856,Z1856⟩,⟨Z2626,(R Z6602 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z478,Z4099,Z7706,Z478⟩,⟨Z1350,Z5098,Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z5688,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2872,(R Z6778 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z570 16),Z4327,Z7782,(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z5853,Z2253,Z2253⟩,⟨(R u60 Z3066 60),(R Z6894 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z7155 u108 108),Z35⟩,⟨Z901,(R (R Z4623 u39 39) u103 103),Z901,Z901⟩,⟨Z1760,Z5479,Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3800,Z7514,(R u8 Z263 8)⟩,⟨Z1167,Z4986,Z1167,Z1167⟩,⟨Z1930,Z5603,Z1930,Z1930⟩,⟨(R u113 Z2726 113),Z6656,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4147,(R Z7726 u64 64),Z501⟩,⟨Z1383,Z5128,Z1383,Z1383⟩,⟨Z2158,(R (R Z5730 u39 39) u103 103),Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6831,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,(R (R Z4392 u39 39) u103 103),Z7803,Z594⟩,⟨(R u29 Z1505 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3183 u61 61),(R Z6964 u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7241 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z971 84),Z4659,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1814 u103 103),Z5516,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3866,(R Z7545 u64 64),Z340⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5029 u39 39) u103 103),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1960,(R (R Z5628 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2775,(R Z6708 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z525,Z4183,Z7742,Z525⟩,⟨Z1419,Z5155,Z1419,Z1419⟩,⟨(R Z2188 u108 108),Z5769,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R Z6847 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z671,Z4474,(R (R Z7822 u64 64) u108 108),Z671⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R Z6028 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7011,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,Z7285,(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),Z4916,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z5545,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6550,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4051,Z7608,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨Z2041,Z5659,Z2041,Z2041⟩,⟨(R Z2836 u103 103),Z6744,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z551,Z4220,Z7761,Z551⟩,⟨(R u84 Z1456 84),Z5185,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2234,Z5803,Z2234,Z2234⟩,⟨(R u60 Z3009 60),(R Z6863 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4528,(R Z7845 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5303,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),(R Z6142 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7087,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7137,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4583,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u108 108),Z6288,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3758,(R Z7376 u64 64),Z194⟩,⟨(R u88 Z1122 88),Z4961,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1865 u108 108),Z5579,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2651 u20 20),Z6610,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z485,Z4115,Z7710,Z485⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z6799 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z574,(R (R Z4340 u39 39) u103 103),Z7789,Z574⟩,⟨(R u93 Z1493 93),Z5233,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2258 60),Z5958,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6910 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7161,(R u1 Z39 1)⟩,⟨Z908,(R (R Z4630 u39 39) u103 103),Z908,Z908⟩,⟨Z1765,(R (R Z5484 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6396,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3826,Z7525,Z283⟩,⟨(R Z1172 u24 24),Z4995,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5610,Z1943,Z1943⟩,⟨Z2748,(R Z6672 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z505,Z4155,Z7730,Z505⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨Z2162,Z5736,Z2162,Z2162⟩,⟨Z2942,Z6835,Z2942,Z2942⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4426,(R Z7807 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),Z5254,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R Z6004 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z6985 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7250 u108 108),Z88⟩,⟨(R u84 Z1018 84),Z4687,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,(R Z7560 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5034 u39 39) u103 103),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1964,Z5634,Z1964,Z1964⟩,⟨Z2781,Z6722,Z2781,Z2781⟩⟩,⟨⟨Z534,Z4196,Z7746,Z534⟩,⟨(R u60 Z1429 60),Z5160,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z5779,Z2199,Z2199⟩,⟨(R Z2993 u124 124),Z6851,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z715,Z4487,(R Z7828 u108 108),Z715⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5283,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2334 45),Z6060,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7018 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7319 u64 64),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),Z4923,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,(R (R Z5551 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6572,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4066,(R Z7632 u64 64),(R u1 Z408 1)⟩,⟨Z1321,Z5066,Z1321,Z1321⟩,⟨(R u8 Z2045 8),Z5666,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2840,Z6748,Z2840,Z2840⟩⟩,⟨⟨Z557,Z4226,(R Z7769 u108 108),Z557⟩,⟨(R u29 Z1470 29),Z5211,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2238 u108 108),(R (R Z5818 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6867 u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),Z4535,(R Z7851 u64 64),(R u16 Z778 16)⟩,⟨(R u88 Z1637 88),Z5424,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2382,Z6154,Z2382,Z2382⟩,⟨Z3375,(R Z7106 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7145 u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4595,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5466,Z1737,Z1737⟩,⟨(R (R Z2487 u80 80) u108 108),Z6362,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R Z7382 u64 64) u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1133 88),Z4968,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1870 u108 108),(R (R Z5590 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2670 84),(R Z6632 u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z491,Z4130,(R Z7715 u108 108),Z491⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2881 88),Z6809,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z579,Z4355,(R Z7795 u64 64),Z579⟩,⟨(R u93 Z1497 93),Z5238,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6923,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,Z7167,(R u1 Z44 1)⟩,⟨Z934,(R (R Z4635 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1788 u39 39),Z5492,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3832,Z7533,(R Z294 u72 72)⟩,⟨(R u88 Z1182 88),Z5007,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1948,(R (R Z5617 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2757,Z6681,Z2757,Z2757⟩⟩,⟨⟨Z509,(R (R Z4160 u39 39) u103 103),(R Z7734 u108 108),Z509⟩,⟨Z1409,(R (R Z5140 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2179,(R (R Z5753 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u60 Z2958 60),Z6839,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4440 u39 39) u103 103),(R Z7814 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6012,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6994 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7265 u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),Z4716,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5532,Z1823,Z1823⟩,⟨(R u113 Z2554 113),(R Z6532 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3879,Z7588,(R u8 Z354 8)⟩,⟨Z1254,Z5043,Z1254,Z1254⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2785,Z6727,Z2785,Z2785⟩⟩,⟨⟨Z542,Z4203,(R Z7750 u108 108),Z542⟩,⟨(R u84 Z1441 84),(R (R Z5166 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2212,(R (R Z5790 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2997,(R Z6855 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z721 u80 80),Z4515,(R (R Z7832 u64 64) u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6080,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7349,Z141⟩,⟨(R u93 Z1082 93),Z4928,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,(R (R Z5559 u39 39) u103 103),Z1839,Z1839⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4079,Z7691,(R u65 Z446 65)⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨(R u8 Z2049 8),(R (R Z5672 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6761,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z561,Z4234,Z7774,Z561⟩,⟨(R u29 Z1475 29),Z5215,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R (R Z5824 u39 39) u103 103),Z2243,Z2243⟩,⟨(R (R Z3050 u124 124) u127 127),Z6876,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4555,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1645,Z5434,Z1645,Z1645⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6192,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3417,Z7122,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3530,Z7150,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4607,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R Z5473 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3774,Z7393,Z244⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5596,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R Z6644 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,Z4135,Z7721,Z497⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2150,(R (R Z5725 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u88 Z2885 88),Z6816,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z583 16),Z4374,(R Z7799 u108 108),(R u16 Z583 16)⟩,⟨(R u29 Z1501 29),Z5243,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5988,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6931 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7171 u64 64),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R Z4644 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3860,Z7541,(R Z299 u72 72)⟩,⟨Z1200,Z5019,Z1200,Z1200⟩,⟨Z1953,Z5623,Z1953,Z1953⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨Z516,Z4174,Z7738,Z516⟩,⟨Z1413,Z5146,Z1413,Z1413⟩,⟨(R Z2184 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z6843,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4451,(R Z7818 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5264,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3304,Z7003,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R Z7273 u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z1029 84),Z4912,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1827,Z5537,Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R Z6542 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3883,Z7599,(R u8 Z360 8)⟩,⟨(R u93 Z1287 93),Z5058,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R (R Z5655 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u63 Z2796 63),Z6737,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z546,Z4212,Z7754,Z546⟩,⟨(R u84 Z1447 84),Z5172,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2230,Z5796,Z2230,Z2230⟩,⟨(R u60 Z3002 60),Z6859,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4523 u39 39) u103 103),Z7840,(R u16 Z732 16)⟩,⟨(R u93 Z1581 93),Z5294,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6116,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R Z7035 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3722,Z7362,(R u84 Z175 84)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1848,(R (R Z5564 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z4087,(R Z7698 u108 108),Z459⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨Z2070,(R (R Z5680 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2867,(R Z6772 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z565,Z4246,(R Z7778 u108 108),Z565⟩,⟨(R u93 Z1485 93),Z5220,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),(R (R Z5833 u39 39) u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),Z6881,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4560 u39 39) u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6214,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3455,Z7128,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34878 ok34878)
