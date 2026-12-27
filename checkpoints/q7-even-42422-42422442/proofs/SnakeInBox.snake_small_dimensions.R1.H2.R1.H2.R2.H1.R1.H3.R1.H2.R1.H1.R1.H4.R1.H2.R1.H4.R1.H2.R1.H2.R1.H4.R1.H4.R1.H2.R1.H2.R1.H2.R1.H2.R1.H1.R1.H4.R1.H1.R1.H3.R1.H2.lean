import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 1044953867785797712) (lf 57349)) (node (lf 127554490237064) (lf 7895990173451506008088) (lf 127554490237064) (lf 127554490237064)) (node (lf 99135754527527676485861384) (lf 963869282075836468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 140754334613612) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 918817891968114712) (lf 13490004103) (lf 13490004103)) (node (lf 7583834161) (lf 1080958476085461022) (lf 7583834161) (lf 7583834161)) (node (lf 16309215443) (lf 9371954901322555981888) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 738667310071709708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876933) (lf 810743601377476654) (lf 10268876933) (lf 10268876933)) (node (lf 4362543129) (lf 123153624596510) (lf 4362543129) (lf 4362543129)) (node (lf 123159866572952) (lf 1130534357481406472) (lf 123159866572952) (lf 123159866572952)) (node (lf 14020088513050675216444) (lf 1107967979624726550) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12684796045) (lf 112155823800387) (lf 12684796045) (lf 12684796045)) (node (lf 4362543153) (lf 7896026214343152943150) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 129749620490288) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 140753863868496) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679563) (lf 8855301946572114755638) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 6124994647185017716744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 94562496643102) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864357) (lf 900818886352863262) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 8855446071655795523656) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564565) (lf 747675606690611214) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879239) (lf 1008913530995081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 8855247897879028072492) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 137998239137806) (lf 2056415) (lf 2056415)) (node (lf 141304358904001) (lf 828752496758816804) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 794649) (lf 10939760724) (lf 794649) (lf 794649)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 17181925424) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 140753998102576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 900803496679899160) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 8265105215404137693238) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541540398) (lf 1107960283043069960) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5435940873) (lf 10939432990) (lf 5435940873) (lf 5435940873)) (node (lf 9002857884217955877012) (lf 1144014369366392862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1008918475039309900) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 1107963581578215438) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825410071) (lf 900825489529700416) (lf 3825410071) (lf 3825410071)) (node (lf 1126004373065187498) (lf 7527172396562072010796) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 1130537656821645332) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 91264834207782) (lf 3547567) (lf 3547567))) (node (node (lf 12148056197) (lf 1144046257687216240) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 9371954891426951331886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 1153040264211398712) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 83567380250648) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 9371909843336049639448) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783495310) (lf 918839882737614912) (lf 130856783495310) (lf 130856783495310)) (node (lf 1974385) (lf 1044909887320621064) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 112155823800350) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 1144031961553010774) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986683961) (lf 738672805482364950) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507029) (lf 1144019866924638272) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592287) (lf 963864886579478572) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 137999715532836) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 1153055656166457382) (lf 3195173) (lf 3195173))) (node (node (lf 15503515783) (lf 1143997876691779608) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 138005084799056) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 140750642348100) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1108004263508508752) (lf 1204357)) (node (lf 3154485291) (lf 6715425574329711493144) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 1144013269855010868) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1130538762775740532) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 1008889885857439768) (lf 13490135177) (lf 13490135177)) (node (lf 12282405043) (lf 819750793317302302) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 918844280784126024) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 140746883989516) (lf 1990771) (lf 1990771))) (node (node (lf 810731505810817156) (lf 95668451049518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 139646433460254) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1130493675819008012) (lf 761883) (lf 761883)) (node (lf 14093884496544902529118) (lf 747687703466000420) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14765490324) (lf 1008918473160097859) (lf 14765490324) (lf 14765490324)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 17180524592) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 1153055659521900632) (lf 4630585349)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 738665111048454152) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112711552835717) (lf 98966985670686) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 1008905279020367902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 9372026963314640552008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 1098956382188994574) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 819738705199775878) (lf 864791194952532022) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 1126021967398977738) (lf 137998239399950) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304291786944) (lf 891802891542118436) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 352291) (lf 117656066375747) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1130522266074546232) (lf 15906709733) (lf 15906709733)) (node (lf 3473729) (lf 9002893914660080746552) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 8265060162915189489688) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 1008906380411404342) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 1153022668803866632) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 106505) (lf 123156241842206) (lf 106505) (lf 106505)) (node (lf 65424767508519) (lf 963875879145439262) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1144026463994871884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 9076897040647423164430) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48932092846103) (lf 918839882200670272) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 900814491796176940) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130504671606538262) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 828753596270444582) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 774702701744472088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 7084369478396991160372) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 138001997496390) (lf 7986864231) (lf 7986864231)) (node (lf 3457353) (lf 1153055657374416952) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 783709901133471768) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1080947481775046680) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 918839885421969472) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 1107960283043332104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 864785690951942188) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 112158508154910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1130480481410842632) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 828744798566744086) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094446217) (lf 109956800512067) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341879) (lf 1080958476891324460) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 1130531060825522212) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326245) (lf 140749836845104) (lf 3326245) (lf 3326245))) (node (node (lf 12416508069) (lf 7379472332187444281368) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 7527172400960118521908) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 1130533263338471512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424599) (lf 1153040265016705092) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1099005860212703312) (lf 1204359)) (node (lf 11745468587) (lf 7896017195049270280216) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 8855446060660679245876) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1152998479547695112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 1080947480969371672) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 95663149137950) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 9371864833728054919240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1098955282677628940) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 1144009973803499566) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 1130511268005314572) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 90165322580004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 1080976073842098252) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 8265006131814288850990) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 138001997414448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 140753058463792) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1153056760912593012) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 8265006119719660945432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 9371846809433940754486) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994217999302828) (lf 828737101985349640) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3154370575) (lf 105564055535646) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447573) (lf 864791188308672542) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1080976068271833164) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 882783597659455502) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198214) (lf 963877534855512118) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548459) (lf 819749698503360556) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130538755930636302) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1062939679261327396) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 95665833803822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 1153030368606601272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 963853888913047576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 1144014369366966326) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 8560172030501967134728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 663565) (lf 131954482479134) (lf 663565) (lf 663565)) (node (lf 93696104730989123407855654) (lf 1144019866924613662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 131949717749844) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 738671708118220820) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 8855355984270085161004) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1130522263792844822) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 7969876236634862157862) (lf 3277077) (lf 3277077))) (node (node (lf 10847144912193109418018) (lf 864774695634059288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631)) (node (lf 3391821) (lf 9002902928456405270596) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719405) (lf 810742494416699422) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192777) (lf 105561438453824) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1153040260990173192) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 131948912214046) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 137997836484616) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 140747555078166) (lf 1024123) (lf 1024123))) (node (node (lf 828746454143238280) (lf 1008916278633300040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 7379508373079091216430) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1130538757407031332) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 1044942872669356080) (lf 3309863) (lf 3309863))) (node (node (lf 15637880999) (lf 8855211858086892765208) (lf 15637880999) (lf 15637880999)) (node (lf 48933166948361) (lf 900818889842688052) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 140754334449752) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391835) (lf 1062958370958999622) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1108015258624950352) (lf 1335435)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 7379562420672666271798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016382146554406048989228) (lf 9076437670186895654920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 909820592747806859) (lf 83571205759000) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638579237) (lf 95665833492510) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400518164) (lf 1144024264971288648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 675618012652552206) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 98966985932852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 7379508371979579588652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 1130533258238197772) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 1071946878650023972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 532511) (lf 117653516222531) (lf 532511) (lf 532511)) (node (lf 680003) (lf 7527172397661583638574) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 138004547862576) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 1108016358136594480) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 7527172385566955733016) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 918834387863830582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 972852292208689160) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122893) (lf 109955995164702) (lf 122893) (lf 122893)) (node (lf 6936804533563976614036) (lf 963870381587218462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 8855401037858544992332) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 972855590743834638) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 1080963977066709046) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 140748494864420) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 1144037459110920259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 963865986091106350) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 138001863278660) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1107986671322398776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 1143997876692221976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130856783528134) (lf 8265042170506912530496) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 7969885227341442498568) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219401) (lf 139648916504606) (lf 5436219401) (lf 5436219401)) (node (lf 135802102669479) (lf 1008916274136809502) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 1008923972597448790) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913369) (lf 891794095449096212) (lf 7986913369) (lf 7986913369))) (node (node (lf 5973155865) (lf 1080969471201927232) (lf 5973155865) (lf 5973155865)) (node (lf 1548461) (lf 94566322176044) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 1130537656955863062) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1071947978161913894) (lf 3408159) (lf 3408159))) (node (node (lf 12282355879) (lf 963853888912605208) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 7379562419573154644020) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 138003205521488) (lf 15638257863) (lf 15638257863)) (node (lf 3178833) (lf 1062957271447371844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899151881) (lf 878307490654584856) (lf 4899151881) (lf 4899151881)) (node (lf 7583703087) (lf 918828887084204062) (lf 7583703087) (lf 7583703087)) (node (lf 12396716473473078755400) (lf 963875881695756352) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488242360368) (lf 9076897037348888281096) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981059645083369476) (lf 1080958476085649452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 1080981565829988382) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 137997836746760) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056435) (lf 9076626829067826954262) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850651272) (lf 109959484866627) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349)) (node (lf 3440941) (lf 1044943972181000240) (lf 3440941) (lf 3440941))) (node (node (lf 15637717129) (lf 7084333434206809341976) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 8265060178308352278580) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1130538761970434152) (lf 15638241481) (lf 15638241481)) (node (lf 3318163) (lf 140750776565830) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1062968266563715152) (lf 77978150488493595035746308)) (node (lf 127555698213000) (lf 8264925054926368129048) (lf 127555698213000) (lf 127555698213000)) (node (lf 119310502125765) (lf 1008905279020630068) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 1130537662861443182) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 918841536568459288) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161333678124) (lf 94566321848350) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 1080969472007602240) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 828739301008605196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147957909) (lf 819750800632234030) (lf 12147957909) (lf 12147957909)) (node (lf 11511056563710617616408) (lf 1144037459110920222) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778333) (lf 1130537656016338952) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 140747555340310) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832279693) (lf 112163272949836) (lf 14832279693) (lf 14832279693)) (node (lf 11806208975238779568176) (lf 8264961095818015064110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 130849266335792) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3342703) (lf 9003056061838852423768) (lf 1089541)) (node (lf 26941055082509) (lf 8855256894083166552088) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 864791192335286326) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 7305586267904576503816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 107213926793246) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864341) (lf 918833285130780702) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1008916276016054344) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 747675608838094862) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 1080962877555081268) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 810742499248603180) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130504671069667342) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 7305793448880598712356) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 794689) (lf 8322187331) (lf 794689) (lf 794689)) (node (lf 1613893) (lf 900815591307804718) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130511270958104632) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 7305793459875714990136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 9371846792941266337816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 8855401025763917086774) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 140746615554056) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 401423) (lf 5637693470) (lf 401423) (lf 401423)) (node (lf 9002857885867424645268) (lf 900825483422728222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 9371954907919625748556) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 140747018469390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972893719) (lf 900825483422752832) (lf 5972893719) (lf 5972893719)) (node (lf 4362575925) (lf 900814489111822380) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1130493676490096662) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1098969576328527910) (lf 3383707) (lf 3383707))) (node (node (lf 15369412773) (lf 1144046255204073539) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 1080959576402952238) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 9003056044246666379320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 107212584501272) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 8855446045267516456984) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 7896125303430559924288) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 1062924286098538504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 963882476215304222) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 1080987064193646688) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 738672807629848598) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462601) (lf 918844286085726280) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 8855446056262632734764) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 1130504672546062372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 101160438923312) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 6641602569237720039448) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 8855301945472603127860) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 138005219033168) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 8560262135479863541828) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 140751984590928) (lf 1335429)) (node (lf 3020251147) (lf 7084360455804573614104) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 8265105214304626065460) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 140754334679156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900803497552822404) (lf 1008895936929988632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12148170899) (lf 864786790262095902) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 7896125307828606435400) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 828739302619283468) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 7084333445201925619756) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 14093884496544902529086) (lf 828752495148138532) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14765490316) (lf 1008918479804039244) (lf 14765490316) (lf 14765490316)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 140754334040102) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1098997064119550000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 1153055660595642472) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 7527136356769936703512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 8265042165009354391606) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152620) (lf 1153011673687425032) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13758734477) (lf 98960543219742) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 1080962874132037662) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1144024264971616328) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654324) (lf 1107963581577953294) (lf 16443654324) (lf 16443654324))) (node (node (lf 963853893275631750) (lf 900819991971561526) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558540946620442) (lf 819749695819005996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130522263255973902) (lf 1810525) (lf 1810525)) (node (lf 141304291655872) (lf 7969885242734605287460) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351843) (lf 1144031961552699459) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 918829989817319470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130531062167699512) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 1153029269094957112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 8855355973274968883224) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 9371954895824997842998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 7305793433487435923464) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288440841) (lf 123151745310750) (lf 3288440841) (lf 3288440841)) (node (lf 65424767508503) (lf 1008911876090232862) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1008923970718318676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280365782) (lf 1153056754067488782) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1677893641) (lf 105564055699520) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1130511268676403222) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 7969822193439333613606) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 783709901133430808) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 7379517383576880857140) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1130522267014070342) (lf 7449927751) (lf 7449927751)) (node (lf 3539273) (lf 891820483728162884) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 783715955561054232) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 9372026936926361485336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 963875879145603136) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 140746615816200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 900814494413422636) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1144026463994478622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1130485978969063432) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 82468741185558) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280490633) (lf 109964249694280) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668568) (lf 1130533259848810532) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 891820483057057840) (lf 3162407) (lf 3162407))) (node (node (lf 11208532105) (lf 774702704428941336) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 900818887158333492) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130534362850115672) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 1153055658179723332) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 140753058463824) (lf 1335431)) (node (lf 11611234443) (lf 8264952076524132401176) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1008905280899776564) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 639585919246123016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 963865983540641822) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1008916274136907848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 9003074034455920082956) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 8855220876281263800364) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 972867685371478052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253977) (lf 112161125793868) (lf 253977) (lf 253977)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 16844980272) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 1099008059235991600) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 8855301930079440338968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 918834385179476022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 882780298319101960) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 105557613084702) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 900819985864507422) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 112158508220492) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800691) (lf 8707745986390446866446) (lf 8523800691) (lf 8523800691))) (node (node (lf 963870385950048390) (lf 1008906383028650038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 7379562415175108132908) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 140754333843470) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1071946878650286116) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 123156242071648) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144009971320127534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1130538758749208632) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 972878680488017976) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 1008889885857841176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 7527172407557188288576) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 9002893888271801679880) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219405) (lf 10939760670) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123407855638) (lf 918844280247222302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1144046255204073556) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050110474928310) (lf 81369229557780) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48932092846101) (lf 1008911876090257472) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581245) (lf 9371864818334892130348) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 1130531059885998102) (lf 1827031) (lf 1827031)) (node (lf 3162391) (lf 891803991053746214) (lf 3162391) (lf 3162391))) (node (node (lf 10847144907794593103878) (lf 900803493189894168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 8855256909476329340980) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663)) (node (lf 3440973) (lf 1153030369411907652) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 819738699561877528) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 819749693805658142) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510223433) (lf 1144019866924777536) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 9003056017858387312648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 1008900880973979692) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 8322187294) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1130504670667014152) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 828744800177422358) (lf 1040507) (lf 1040507))) (node (node (lf 972861642219094152) (lf 1008916274136809539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 810743596075876398) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 140754334023716) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 140750642249776) (lf 3326247) (lf 3326247))) (node (node (lf 15637733513) (lf 774702707113295896) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1130533264412213352) (lf 16175145191) (lf 16175145191)) (node (lf 3440987) (lf 1071965570347958342) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3162479) (lf 140753326932048) (lf 1597579)) (node (lf 8633859947400709554314) (lf 7379517368183718068248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 864791189650931766) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873101) (lf 1152999579059339272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 107212585271320) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 1144009971319816222) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 8855401035659521736776) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 675618014800035854) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 98961684193332) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1098968476816900132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794655) (lf 123151745450051) (lf 794655) (lf 794655)) (node (lf 1614019) (lf 900815588623450158) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 138004682096688) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 140753461166128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 900803493995544600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 1008906378532257846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584177088541573222) (lf 1044909887320358920) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288457229) (lf 109964249595934) (lf 3288457229) (lf 3288457229)) (node (lf 9002857885867424759972) (lf 1008906378532012062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 963882478765523020) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1044913185855504398) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 100066497888310) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 8855301941074556616748) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 1130511268542185492) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 8781695104366632828964) (lf 3416479) (lf 3416479))) (node (node (lf 12148121765) (lf 1144037463741677664) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504451858498) (lf 9371909855430677545006) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 1130522266879852612) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 140749837041720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 8265105198911463276568) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 8855337980866691924032) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 663601) (lf 139646432993310) (lf 663601) (lf 663601)) (node (lf 135802102669463) (lf 1080973869248479262) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 9371954913417183887446) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 1098959680724140052) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092846089) (lf 105564056027200) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 1144008871808499756) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1130538756467507222) (lf 6510288977) (lf 6510288977)) (node (lf 3440927) (lf 1098969576328790054) (lf 3440927) (lf 3440927))) (node (node (lf 11745419399) (lf 1008889885857398808) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 138004279394384) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 1071964470836330564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 900809545872900120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 94563637493790) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 9371909865326282195008) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 1153055654153191432) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876947) (lf 94568939749420) (lf 10268876947) (lf 10268876947)) (node (lf 3825655833) (lf 117656066375710) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 1130522262853320712) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 882787995705966614) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 1144024267454660680) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1130512369261789222) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 140750776483888) (lf 3457325) (lf 3457325))) (node (node (lf 15637880969) (lf 7379481339386699038744) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 8855355988668131672116) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 140754334580840) (lf 16175145161) (lf 16175145161)) (node (lf 3375457) (lf 8560262136579375169606) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1071975465952673872) (lf 1106053)) (node (lf 127555698196616) (lf 783709906368053272) (lf 127555698196616) (lf 127555698196616)) (node (lf 110514274869385) (lf 1080962874132299828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1130538762373087342) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 83568521404440) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 1144008871808172062) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 9372026958916594040896) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541480) (lf 1098955282677366796) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190661) (lf 819750794189783086) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 131949717749790) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1130538755527983112) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 9076897045045469675542) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12617678988) (lf 963882476215304259) (lf 12617678988) (lf 12617678988)) (node (lf 141300197744825) (lf 8855256906177794457646) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1130534359494672422) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 134148203872304) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1153051261475323992) (lf 1409359877)) (node (lf 59926672416805) (lf 819738703387082776) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 9371810780636921724982) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 675614716265152520) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 95668450738206) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 98961684070430) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 9371954905720602493000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 78070694674446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 98966986260532) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 882795692287361060) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 303139) (lf 139646433132611) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 918829987132964910) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1130512370469748792) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 882806687403638840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 918817892505059352) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9371909859828724056118) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 828737103596027912) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 663567) (lf 117653515821086) (lf 663567) (lf 663567)) (node (lf 1499191) (lf 918839882200645662) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1080976069077368908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 9002983963562884136974) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759301641) (lf 900827140743299136) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 8265042159511796252716) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 1107976775717486630) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 139648916504700) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 9372026949020989390894) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567)) (node (lf 3408201) (lf 1153049060304551992) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 1008889887736987672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1071931485487497224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008918473160097822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 1144037459111149664) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 747680004737122326) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507017) (lf 918844280247222339) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 1008900882853265452) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 137999715794980) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 1098979471933243440) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 864790092823658548) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 17181925456) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 8707836088069808390212) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1062977062656868432) (lf 1597573)) (node (lf 7181017131) (lf 7379508360984463310872) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906181) (lf 8855401024664405458996) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712109) (lf 140754334695542) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1138699) (lf 1008889885857701912) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 900815587817930782) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 8265060189303468556360) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 9002839847275296391180) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30238650343447) (lf 1080959579020197934) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 783720898799976492) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 137998104920076) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 882795691481890852) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120958896734348) (lf 1080976071694614604) (lf 120958896734348) (lf 120958896734348)) (node (lf 140750441922748) (lf 864786791604420654) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 138001057775664) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 140751984590896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 1153055660864077932) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 864774696976515096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 8855337975369133785142) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 7305658325498614562824) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 918828891447050372) (lf 100066497314846) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 98964368424990) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 963882476215369804) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 140747018207246) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963870386017198226) (lf 900819985864613942) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758318907584) (lf 972867685371740196) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1008901980485746734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 891813886658396216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 918817895189413912) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 1080963974449463350) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 882780299124572168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435924489) (lf 123158389325854) (lf 5435924489) (lf 5435924489)) (node (lf 65424633258023) (lf 1080969471201902622) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 1080981565829988436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365750) (lf 675621311187435540) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3825410069) (lf 105558753960000) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 918828887621337132) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130512368188047382) (lf 15101321431) (lf 15101321431)) (node (lf 3457297) (lf 9076626837863919976486) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 810731499300306968) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503777927) (lf 7527091336166825705524) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1143997876692549656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 1008911876090396736) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 8560262102494514708488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161436819) (lf 900814488306475052) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 117653516222494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 1130493675550572552) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862694456) (lf 1098960780235505686) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007061) (lf 963880277192015939) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341871) (lf 1144008871808827436) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 1130534359360454692) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211559) (lf 107757508788272) (lf 3211559) (lf 3211559))) (node (node (lf 15637733541) (lf 7895981166252251250712) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161893) (lf 1130537661385048152) (lf 7584161893) (lf 7584161893)) (node (lf 3211609) (lf 972886377069412422) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1071986461069115472) (lf 1597575)) (node (lf 15772000427) (lf 8855247886883911794712) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 1080962874937835572) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792233005) (lf 7969633025762309292040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 83571205496856) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1008901980485435422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 1080973869248577608) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 9076897039547911536652) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 900827139937992756) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 9371729710346070769708) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 137998105182220) (lf 1827037) (lf 1827037)) (node (lf 141304358953151) (lf 1044925280483147812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4362330137) (lf 112158508154947) (lf 4362330137) (lf 4362330137)) (node (lf 581699) (lf 864786794288775214) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 138003205521456) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 1108015258624950320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 864774699660869656) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 891787497708060680) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745222791) (lf 107215269134366) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 918834384642424862) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1144026463994544204) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 9076680867865308987406) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 1008906378532118582) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 864785692092792876) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130493676355878932) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 1098968476817162276) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599370608674) (lf 123153624596547) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 8265105211006091182126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 140754334187576) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 1062950674377605176) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 1080947480969510936) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040648847) (lf 900825484228100160) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1153029265873731592) (lf 17114718443) (lf 17114718443))) (node (node (lf 401417) (lf 8322048030) (lf 401417) (lf 401417)) (node (lf 135802102669491) (lf 109956800512030) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 139646433460308) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372058511608756486326) (lf 1098959680723877908) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410057) (lf 1008913531800387648) (lf 3825410057) (lf 3825410057)) (node (lf 12685058221) (lf 1008900880974118956) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130533258909286422) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 972868784883367974) (lf 3277079) (lf 3277079))) (node (node (lf 10847144912192639614982) (lf 918817891967811608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 819754096549871668) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 972885277557784644) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852209159) (lf 864780748853870616) (lf 40133852209159) (lf 40133852209159)) (node (lf 4362477615) (lf 864785690750451742) (lf 4362477615) (lf 4362477615)) (node (lf 7583965257) (lf 8265105220901695832128) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 9003074032256896827400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 1008913530458210348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772813337) (lf 139646433132574) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 1130511267736879112) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007731) (lf 7969822184643240591382) (lf 1007731) (lf 1007731))) (node (node (lf 972878684850667668) (lf 1080973869248479299) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114341567) (lf 8264952088618760306734) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 137999849750566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 108857020432432) (lf 3375405) (lf 3375405))) (node (node (lf 12416491657) (lf 9371720692151699734552) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 918833285667848244) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 1130534363923857512) (lf 15638257865) (lf 15638257865)) (node (lf 3473755) (lf 1098987168514834502) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1108016358136594512) (lf 1335443)) (node (lf 1417261) (lf 819738700702728216) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 666607517010395144) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 1143997876692082712) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412517) (lf 819754091852234782) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 963880279742267464) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 738668407435853838) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 810742496564248620) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1130485979371716622) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 1107975676205858852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 123158389325908) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 138005084799024) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 1108019656671526960) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265042148516679974936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 1080963973643927606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110621361578709332567834670) (lf 1071931485487235080) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 122889) (lf 112155286855710) (lf 122889) (lf 122889)) (node (lf 9002857885867424759956) (lf 1080963973643681822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 9371909871923351961676) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1062927584633421838) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945346069) (lf 1144014371850010678) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 864785694777147436) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 1130512368053829652) (lf 1810637) (lf 1810637)) (node (lf 3449251) (lf 1153055656032239652) (lf 3449251) (lf 3449251))) (node (node (lf 11611185285) (lf 131952335093872) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 8855446057362144362542) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 9002983986652628320312) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 8855401009271242670104) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 900825486912454720) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718383) (lf 9002902895471056437256) (lf 17114718383) (lf 17114718383))) (node (node (lf 10035389090457404407816) (lf 139651063988254) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 135801968418983) (lf 109959484866590) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1080981566635507798) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 9076897043945958047764) (lf 7986815065) (lf 7986815065))) (node (node (lf 84122774184073) (lf 105561438314560) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 140754333909014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 9076770953051996094502) (lf 3490079) (lf 3490079))) (node (node (lf 15503581351) (lf 1080947480969068568) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 864790090139303988) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 138004547862608) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 1098986069003206724) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268778631) (lf 900803493190197272) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446957) (lf 963864884028997662) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8855446067257749012544) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 1153056753664835592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516071190675) (lf 94566322036780) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1144031961552699422) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687640) (lf 1130531058946473992) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347548) (lf 891795194960723990) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 221203) (lf 1144024264971190339) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 137999850012710) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 118753162035248) (lf 3359023) (lf 3359023))) (node (node (lf 101166211170440) (lf 7527055291976643887128) (lf 101166211170440) (lf 101166211170440)) (node (lf 99135754527527676485877828) (lf 918833288352202804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 1130534364192292972) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408225) (lf 1153040265150922822) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1138821) (lf 3162467) (lf 1098997064119550032) (lf 1138821)) (node (lf 1400875) (lf 9371729699350954491928) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 98964368687156) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 140754334629998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 963853888912908312) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 810743593928343582) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771729391762) (lf 1144019866925105216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663525096) (lf 1107962482066325516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 1144046255204073502) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 140754333794312) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 747687701318516772) (lf 2089087) (lf 2089087))) (node (node (lf 14765162636) (lf 1008918477656555596) (lf 14765162636) (lf 14765162636)) (node (lf 106115624304824) (lf 819750798014988334) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 135247849717808) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 9076897081329353392216) (lf 2483101701)) (node (lf 59926672416781) (lf 9371765728147973521432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 900819986669961270) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 738665108900970504) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472325) (lf 107214061027358) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 963869282075574302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 1080973870054113352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443654372) (lf 972855590743572494) (lf 16443654372) (lf 16443654372))) (node (node (lf 118209782145159) (lf 98964368547892) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 7379517379178834346028) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130512367651176462) (lf 2056395) (lf 2056395)) (node (lf 141304291786976) (lf 7969876235535350530084) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 319523) (lf 1008923970718318659) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 7896125293534955274286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 138001057972280) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 7969876246530466807864) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 7896125281440327368728) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8855446061760190873654) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 9002839845076273135624) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219407) (lf 117653516083230) (lf 5436219407) (lf 5436219407)) (node (lf 31339772698647) (lf 105558753935390) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 9372026965513663807564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 9003074035555431710734) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346057) (lf 918839888039215168) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 8855337969871575646252) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 137998776008726) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 140748628820006) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 139646433460291) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1144009971320455214) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 9076897063737167347768) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208351879) (lf 774702703288090648) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 9371954879332323426328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 8855355995265201438784) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 1098953083654373384) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1080976068271767582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 1144046255204171888) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 7305658333195195957270) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007063) (lf 918844288233209928) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309023) (lf 9371954890327439704108) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 1130522264732368932) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 1107986671322202160) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 7084324427007554584600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9371810779537410097204) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130531064315183192) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 8781623064364780814404) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1071984262045827152) (lf 1138823)) (node (lf 3154468875) (lf 810731501447970840) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 9371909858729212428340) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 6789032397843495747592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 918829986595848222) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 8855355999663247949896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1062926485121794060) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 95668451377198) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 7895990184446622285868) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 1130504670935449612) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 891802890870849572) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563215) (lf 1080976068271767619) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 7896071250339426730030) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 138001863180336) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 1099005860212703280) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 9076897093423981297774) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 7896071238244798824472) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 900819989354315830) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 747672310303211528) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 100060054863902) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1144013269854748702) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1008918473160163404) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443539636) (lf 9002839848374808018958) (lf 16443539636) (lf 16443539636))) (node (node (lf 7896026202252887867526) (lf 900827140072210486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 8855256905078282829868) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130537656418992142) (lf 6510321741) (lf 6510321741)) (node (lf 141303352131776) (lf 1044925280483409956) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1400995) (lf 1080987063388209219) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1080959575597416494) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 9002902921859335503928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 9371864807339775852568) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 9372026953419035902006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7969876220142187741192) (lf 17114734831) (lf 17114734831))) (node (node (lf 401421) (lf 131948912074782) (lf 401421) (lf 401421)) (node (lf 65424633159703) (lf 105561438289950) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 123153624596564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280234678) (lf 738671705970737172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5972893717) (lf 963875879145463872) (lf 5972893717) (lf 5972893717)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 137998776270870) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 882796791798988838) (lf 3195157) (lf 3195157))) (node (node (lf 10846928735012479320070) (lf 819738698689265688) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044231) (lf 819754093865517108) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130533262130511942) (lf 7986798663) (lf 7986798663)) (node (lf 3375437) (lf 8560181070686570725444) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 810731500307120152) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 783720896249823262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1080969471202066496) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 9002983960264349253640) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 945853788350218387) (lf 918828892922937388) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 123151745450014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 1130494775062216712) (lf 5973286937) (lf 5973286937)) (node (lf 1693417238545760312) (lf 1107967979624464406) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119309428007049) (lf 963880284506996808) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341855) (lf 7084360467899201519662) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130537657895387172) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 972885277557686320) (lf 3260711) (lf 3260711))) (node (node (lf 12416508041) (lf 8264916047727113371672) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745221) (lf 8855337974269622157364) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 1130538760896692312) (lf 7584161865) (lf 7584161865)) (node (lf 3359067) (lf 1044943972181082182) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1099008059235991632) (lf 1204363)) (node (lf 11745452171) (lf 9371756720948718764056) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 9372026952319524274228) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630988) (lf 9002650693891923230728) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624270987) (lf 89620399226904) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1080959575597105182) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 109959484964936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 1153055654421626892) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517438318590189256710) (lf 918833285130903604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 7084360466799689891884) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 1062939679261065252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6509813785) (lf 1144026463994478659) (lf 6509813785) (lf 6509813785)) (node (lf 614467) (lf 9371810776238875213870) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 138004279394352) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 140753326932016) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 9371810764144247308312) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 8855355989767643299894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574823) (lf 74772159791112) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95667109314694) (lf 109962102112286) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 100061195714590) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 891790796914212878) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 1008913531129298998) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1130494775867523092) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 1107975676206120996) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 123158389555296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 8855401021365870575662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 1098979471933440056) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 83571205898264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 7896107289032050409536) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 891787498379329544) (lf 16040943791) (lf 16040943791))) (node (node (lf 663561) (lf 13087244318) (lf 663561) (lf 663561)) (node (lf 101717107859607) (lf 963880277192015902) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 8855446079352376918102) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 828743700665794580) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972893705) (lf 1080969474624847936) (lf 5972893705) (lf 5972893705)) (node (lf 1548469) (lf 1080958476085788716) (lf 1548469) (lf 1548469)) (node (lf 2089183) (lf 1130534358420930582) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 1062940778772955174) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952352403462) (lf 83568521101336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 9371765743541136310324) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 140754334302278) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 1044942872669454404) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899020805) (lf 864774695835664408) (lf 4899020805) (lf 4899020805)) (node (lf 62126769446959) (lf 900814488306286622) (lf 62126769446959) (lf 62126769446959)) (node (lf 7584096337) (lf 8855401031261475225664) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 1153051256106614792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 1080958479508570156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1008923970718318622) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 1130512367248523272) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089211) (lf 9002839852772854530070) (lf 2089211) (lf 2089211))) (node (node (lf 972878684850667656) (lf 1080973874818842696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 810743598760230958) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130504672680280102) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 972886377069330480) (lf 3391789) (lf 3391789))) (node (node (lf 15637880997) (lf 6715398552731947221016) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852041) (lf 7896125296833490157620) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145189) (lf 1130537662458789992) (lf 16175145189) (lf 16175145189)) (node (lf 3490139) (lf 1107994367903793222) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1108019656671526992) (lf 1597587)) (node (lf 26941055131685) (lf 7896026202248525037592) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328511995280900106) (lf 8265006136212335362102) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307900154029) (lf 1153002877594271752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167751181) (lf 94568939094046) (lf 5167751181) (lf 5167751181)) (node (lf 31339638464533) (lf 864790088797028382) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9371909869724328706120) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 738668409583337486) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615582834823) (lf 1008905279020490804) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 141304358904033) (lf 140748494602276) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 532505) (lf 131948912214083) (lf 532505) (lf 532505)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 138005219033136) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 140753863868464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855337958876459368472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 100063880314934) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 1098953083654111240) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3288457225) (lf 112163272884254) (lf 3288457225) (lf 3288457225)) (node (lf 9002839869819446395028) (lf 100063880069150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 8855446073854818779212) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 1098956382189256718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1677910025) (lf 1144021519950659638) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 828753594659766310) (lf 3482023) (lf 3482023))) (node (node (lf 15369347237) (lf 131949717749827) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1008901982364893230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 9076770962947600744504) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 89620398456856) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 963853891463200792) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 9371846814931498893376) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 972852292208951304) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 1144024264971190302) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 1153055654958497812) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1144019869408149568) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 8855401020266358947884) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 1130494776941264932) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 9076897053841562697766) (lf 3178789) (lf 3178789))) (node (node (lf 12282290311) (lf 83571205455896) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 1107993268392165444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110511187370119) (lf 900827138058944536) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703085) (lf 1008900880973791262) (lf 7583703085) (lf 7583703085)) (node (lf 7718215763) (lf 1008911877969543232) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363561) (lf 738667307924226060) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 1144008874291871788) (lf 12147925139) (lf 12147925139)) (node (lf 3825639449) (lf 1080987063388209182) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 1130533257969762312) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 1062931982679932950) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 221195) (lf 1144024269602144328) (lf 221195) (lf 221195)) (node (lf 4362575921) (lf 7527091332868290822190) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 127550328799280) (lf 3408175) (lf 3408175))) (node (node (lf 127555698213028) (lf 783709903683698712) (lf 127555698213028) (lf 127555698213028)) (node (lf 99135164195684672269221896) (lf 9371864822732938641460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 1130537662727225452) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 1153055658313941062) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p30608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46963fc8770a347069c1ec83930be219843318f331e7246843b6877310821e8440487b10f860ea41df917f0c16126c79b85750bba1c4c34486caa343069c0ea918303a60b1479b82450bba1c4c896919f8b0e197a8cec05f1c52019425ac0bd1d3d12be25a84af0a51466e411863ea3334394407519781aa3c428cac24903a5464e2c386a6a3230e4c2d184890755463e3d087c3077943e63738f34899b0e7420290f88997132c28e84cca31b1a3c2db8590a317122c1d55189872601641ec84a322fe1efc08c51878b6e43ea8c2c39b20b1460e167917aa3031ba43718f21056a3cd23dfc2c30f7d45fe2e784a3077d45f640a807b0e931fe43a442ed8bc6018c1e842eb85d60cd41764117806a451a028c051031e045a8bdc1a722e545e625c83d0a2ef00240028128a2eb069c0e9911100f545ce2e3805703a945c60d380e102760b1c0ea811922df1dbc161c81f0ea90afe161832f057d45b62a983c3098945ae2a68564a2d3153c2b450ad86f642b2098c13117ca0d3458b4131868e0d0c1a28b22825b04c4008812c8d5f108422d46ab8d5e15ec3554631802e028c82e462d8c6215e431651678de214dc04f85070c2a08c48b2c84b0ef720b43bd51638d3e1a8c638409788c2116404b80b6a2c3082412b515f85c60b6c0ff515d8a76159243ad15d146606644ee485fa2be21d40cc885ea2bf064c0cf88b0a2bb064c0cf8acca2b70ddc172515981c604aa8abc5770af2197a8aad1530326068454a5153940645460cd89caa0a3095c37990508e671ccc407514f8d1e44b28a6c0e302113aee7528ebd0ce23aea8a5c08f016d45262a98528a28f023c05651458dee1caa369c68f0d591b3e36785810da5450e4f7819314fd45067c08f830cc63dfa89fd13f14c6066c4ee513f8326068457f513d835a44ee2f281e6a27314e486c513783de099a21ec373087944d61cd8539076d15b60d088748ad715b428a856aa26714ec86c485d90ba1e7e19587ad0f3d44c616988570f2320e43c8512f8d761adc513512d8bba1c4c366512b873616dc1db5129a24e44a40d1819b13a144a689389db033228c2893c1930342067c56551258d9a1b2c17184c6a2470dcc32f512188a614a288fc2c903a944761b983868e671ccc88dc7bb077944660098590a04f174c1dec39507793efe81386e50dc63efa813cfc70dd2409a88bc39500b60efa88ac2890681444e0d685e10b21444682a87448f0b20c43c2510f8be2074c82a880e8f0720fc3c1510d81b6033c748510b81b6399a3ecd0e50fb1214642888530fb9442636b8de2a20f0fe41ef8cf6a20b08441324d419b620a7c6a0510380ba116a880c48f21ff21243f0c8390fc141263789048a1fb197405b845aa1f70e6c20790f980760ed287bc5910df21a4c29450f5872a069c3b587bb03aa1aec1df50f3881a17f2878c6910d4d43be17d8301183143b61af8382906f2124376873d8e7a20da875c3470dfd43a629886fca1cf0e4c1d443bb872a0eea872c83f0f7506de0d281b68dff1bc437f50e380be022a870c05d00c6116a37ec6f10df9437e378834b0dfd43761c9859907d60ea286dc5b10d4d43662a785648e131bcc35b87088a0f0d3430a8702887b08441354437886e141c21e50d78a5a13842ae50d58a6e183c824475b86ea1c6a1c8d09f0eb50e3e1c8832d071d434e02283b0a1a341043fd50cf86f61c72866c59b036d432e25b83d0a1930b8c85f50c78bc61a3c16d86d09e9b0a441a04f4b9e961b747a64f5d8dd21b7c7ae50c585120b9a861c04502114306071812e8e3b1bdc38e4799903e1e62221c5b308860eda40dc83f10351ede3fc87b68ec321043b050bf8d1e1b4285ec0e506811da60718043056e042239cc7390ed142ee29c90b98842112a85bc1ad03cd42d60718128a16714ec81b50b18b0e1aa2857c317210942b637b85570cba1c6a855c1ad0bce079a854c35307191ed63da8751903e1d4240cc8311031429e34786a6a14b21043d847e590a61f923bbc8470eed428e82287fca1431f9442988428fd720143f5509f8e7a1fa284ec53d21370d4c0c550998f6e1fe43b347ed8f6221043f650398a7a40e284bc7b11082204284ac69f06961c02849c6030c5542464158676a11f1e2c41c8848a11b0aa442888530f0d422e10882668c4f084431381bf047942262bb86cc908b1774366473b908a184439d88270cf520ae428885310491cfe39f882aa10f4104421508586a20e1a841c317070d40f6189903ca1030cec137507f814e062a83ec1af03620d0283dc211048141e6057826e8e871d0c3c682d2a0cb41941c1507783760d5411d4789908e1e2283ac39f074214a2839c287055141c626b847d092541be23e84a8a08f411c33d506d8c2208c2835c28920d308441aa8340a0cf1bc417e869f07061bfc832d0450f49418e4e98aa120c30d5c82fc103031141760c5818706ae042282dc28705a541662db83b4a0af1d7c82ac83f0ed51eae42e83830e831d043d548078e66201c2ba5051a0a21c3a829c11f02ed414642c8781905a1e02827c37b06e61ca2826c257104a1df6429877ca097038c01050498cee1c0c823c827208b211c422475790a61d5a821c85b0ebb20143ae504190a6214281fc311207b0d3c1c3503b86aa08f281cc0ab206f0d640c55035811205e2819c42508b1) (ReplayFast.packedGroup 6 0x147c8cd44b59e5e0ed412d806322f23b8c8658f370bb205241e9839d07a2126c8fe8f2084b707f40f3cf2f03e63c8471481e71c523cb48e78f2d1e5e05241f88f2521f216b485341e79e223cbc1da806f1e42432c79b879b236a05241e98f2f076a1764790806f22f2432c79b839d07a212ac2a98d6508a2115429491f1035a359425a81e704be096c8678f390ac21aac878872b069e0d0225acf390ac243c4174837106f21caa1dac4b5076a38a4788805d0f2d147e33f868123610ed625a81491e520f6c7928f2f07a616b400a800507691186210852888bb117428f8460896b12d48d9d2031e5d1d3e0b391e0896b3ca43a78f211e5a3cbc8f5814907a63cbc79683d71e4a16b42fe8661096a3c2478880cf1d02476c79891b3240f174c02d81a70492481a3a7c74f1e51481e30081d30c7e1dcc3d08822881b16b420640bb8176022c01a8e808e9f12d49038e290e9e05947848f2100b605241e992091e6e447c3b987a10f86022c00485d300b60e54095920b89360f02904c165097613fa8fbc71f238315442b4474f896a3c2402d8f211dc61d4c3b987a10f86174c1ca874f1e6e128c1e0479781863a7a3a7c14907a612d4784805b1e423c4477187530ed620fc3cb82c7240e38a48d78ed102761d3c79291871e6a0a8c181474f896a481c714814907a646bc79784b51e12016c7908ee30ea61db4420874f1da204ec01880e1238247da903c07303f91e6e2d591f08b9f214c3cd832a896b3c4479781f301aa38a20a4c5cf0292018c7148069096905262e78f2f0292480e0fd87b4a3d30dd4390838ca3cb43ec79251b5817e3a7a8d8cf330c023cc28d6c1a7236146762a78562a32f1a3c365487d9e6e3ccc8db86ce8f6b465c71441498f6a01f40308f2100be3b8c02e919d1e5a0524040887ca33b01f4030805d00be3b8c7908413028221f67848f211dc60b1c74f8a1b1e22091c8f489fa8f6b3c8479480491c5246b479687b51e1221f48ce8ee290fb127c43e47b58f6a38a28d6cf21009247940358f09236a05548d651e5a36a3c840248ee323ca1ed478451e5828a47928fbcf350546123407b487d872a21f28f2c07b22221d4a43ec5d323ee1d4a3dac06709691d4e16391ba8b9f3cbc8cb8e290b9e07ec3a940f58f6a03d23a9c5d9073a102c1e88f2123ca3c842ec839d08160f4424d8ee324063cb40a481f3240e3c24045887d2396015c01d80371e4a3b443a9856f22e1481e7908ee324063cb40a485d9073a102c1e8849b03e6020c7848f1123963b8c7848057034e0e7406780c31d023a7c04784551e6609242e681d30ede207c3aa811901be00848a581b122b624aa901cf210bb20e7420583d10936432c79b91fda35e3b440f98f0900ae17448b851af82d6208601b808a8b9f465c7148f2f03f63ca44108f2123fa3b8c1ca81f31e123c440d3805b0ba6480c0458413082217d42fd8f2d093a3cdc2e79207077e1f043fc87712376074c16282491e6646bc79c5207893645622e7cf211e123cb424e8f371e4a174c02d81a71e220e5476881530062173c1df87bd0f8221043fc87b10ee246448dd81d31e6a0b1417b82f904f21a3c5198a150d9a48161ba903e8b9f3cb47908f09093a3cdc02d849b0dce3cd434786d1058a173a901c0352403033c74051fd80b20e540f98f090ba60b1c8dd87730f421f0c1df849b093e3cb420984fe90433ca404491fd1dc605947968f21072a07cc7848f1100b6174c24e80cf01863cdc7408e9f0bae023c8ff82c5240216ac34785fd0da21b34330849b0e0e0efc05b87c10ca609143fc8f3310421902900d0f91e4147fe02d85cf8b9e46ea8fecf2100b207cc78481a70ba60b1c2e781d4a3cb130c79b917923c9466e3b98f330f421734124919a893b016c24e45cf8b9e1dca506ced11e423cd415f82a3141947ee09b8ed081eb00b4070848b01e947e61cd83b4a3ef46941df51f5893613fa8f9c5230a3e13128f8c6db1e6947be1a98184a3db0d4c1c351eb8bae473a8f4d15b06ee0cec13251e7a1ca0efa8e9c7b11082016c8e947838f061daa8f2c6e11e5946ce8d98f328ea700c424580e1075604643d7883f0ea5478e16381d4a3b70e6c02091daa3c312ec16d812c85630ac41568340893b12748d2911ea35b46b403d51df8842117a88fc1a7223d472e16482c723963cda30cc6010c3147760708118a2f317641ce840722f145fe1ca82cf22fe46ec8d2d1a50f81476e22383b2a3b3174c1ca82c505b646ec7718773093e1e843e183bea1970e742eb840721950b8679985cb07790b7616e82e10681475e42088090ae9060604881810681475615a86aca3a71ef481351d1834e013488fc5d1223d473e3708f36a39b429c79a50c182be4302206c39b0819464e8c98628a397130c77151c9834e17640ea85cd1e6619fc38985fd238f0f0c36551c584320d028e1c0292321470634791bf8b561a9a31dc6670c7546f60d385d1059e0752181c38106051036022840ca377069c2e981d4a3733ccc8dbc7131e7146d601180291e4a0e6c2d6840d881a0ed28d9c67f1e7146c612381d2a35f1c4c2e981a7072a44b436785870936197c1df82450f8246940e951ad8e96173e3d087c3204d12761ca85cf093a0efa8d5d18f23414166002801520b142fe85f8f34a35342943de518fa31e1dca8d3c2b50211)) (q (ReplayFast.packedGroup 6 0x198c768849f02923ca42e283950f6a12b479b86d71e6a461c79280310ed63c2434490f51e6620fc3d7880f0752147c2f884291e62198487c476b811a21a2256c49f011a3c8417081491e5217143da81ef09760b6c78486cf0d1246e2046c2e1011a052479485c505f60eac784918f23750eae0a486e90f2e3cb2170c08d1dc647ec78887b5006e023409a8f290292359417083d307c60f647968f250736461c79a84ad07610b867718f2902920b84784917f1e6e0eac2c98597093e3cd4796868f23021ab21d5cf29029202342e2839523c21e843b991bb02220efc3e087f9102a202479c42e18f6a1dac0a48f290b8a1ba479682e12332127c0a486e50dbe147c79a83ab1e6d0b8679482e110d3457c79048418a2a146422d45ff8b66476a0eac37720d5023679487b50292023479683e30dd21b743718f211e6e3cd479c81ef0d1e3c248ec863c811b023479487b5029235940b581d507a60f64792839b230e434c79a84ad89fe140429c86d70a9a3cdc256846083ab023424f8f290bfe3c240ea8f210cc63b8c79c8869107e203c78888098292171434485f11e6619848d547bf8f421dca3ddc7130d9d198e3da816b006e052402f80e3234e3cd436b8f3705b612ec86041d5893e05242e283950dca1b7c79a8f371e721a3c8f58f3103aa3b8c8f187730f421f0c40b83bf0be2126c33187b11e65075624f87b502d605242e2805f01c612ec0ea87b1107e3ccc40792148bff1ed42ff876b83de3c822ffc49f02923ca42e286e50dbe3cd479b82e10f821fe440a91eb1e62147c78842e182921b7c79b86e51e6a1a3c79c85c5072a0efc24d87b105c107560d383950ed61eec0ea83bf058a126c097449f8f6a05242c9859923c902360a48f291da202348b88f090bfe0f8c36e86e31e6e3cd479c868f0c7a05241f185c5072a0b1416d8ee3093e12d43df83be8c7b05248968f331e22069c2e283950cd6092434481d30ae21dcc3d087c310460efc43e863c8bff45c4784808d1e52052479685ff07a60f6479285ef1e2205243da91871e6a3ce436b8f3702de3b443a78ee301c22024162917b0ede207c3aa91f5023120260a485c5072a20243b9876f0f42207c3e188230eaa21041248f330e26482c36748419da203843da803b02de05242e283950116017474f88411e660f04320887d8936480a420c7130d9e126c02848098f6a069c0e982491e6644b42bd90fa8e6b108422645ff811a3cb48b88f091da23ca42ff87351dc51ec62ee92088e6b05242e2839522fe3c4479b87351e6a165c3448f391e661c4c8f087a10ee645ec8d082c50cc21b3c2f8849b23ce203a39ac7b5230e3c9401887348d13069c3444735829216648bf8f370b8a44ec39a45ff9da23cb40d381490b8a3c442ff8f350b2e1b5c79b82db09761b3c8db8f330d130924335910e8bff1ed47888f2d034e05242e28395230e3c942cc803110fa0efc3de87c110821fe440487b1102a17c43388f310bfe16c434486a690fb3c440d381490b8a126c8d191bb03a60b1435d824910f944ee89d8148a393180c81951a3829246262e2918ea2e302348afc1ef0f6944ee2e28732811b0234909511b8dd23cb2434c1490b8a446a046cf2102923ca43da808d07b23c948c391c8811b3c840a48f290b8a023477188691e12069c36f8f37231e075416281490dca3cd434784bb23fa28362bb86a690d302347718f2102921e5e8d881490bd612ec8af85e523f902367908ed11e521ed44348f0900c23ca48b88f110f2e1ed47688f2110d23c2478881ad01c205242e28395141a103c04650bfa33217c2434c1490b8a1ed48bf91e30dca3cdc3b98f350f42461c40b8f250b3200c439ad1a3075747ac798408d9e4a1664018808d0e6a3cdc2f2913b04c63ccc33585f11022203c420883f0f621eec1d583bf091a126c85f473585964622046c1490b3217141ca81d9016e02341de87bd0f8221043fc8735102a000c2f8827910d128360a485eb03fe06b47888f210f6a35940458a0d000e480450d82cb1e6e1794347913b0d9a1b44131825f05f21554799871b145219ac3908a3ea403076405b517182163c840a48f290b8a0e542f58f1103fe48043cb921b2296126c13183bf1e661f0433587f9102a154c22c91710a46133a90dc7b50112486c8a581dd23fa3cdc16584a31851486e0ec914aa433108422c46318a7a18c290bc4b909fd1f7e42387dea42b198c2f8518b872616648c551cd872a4732909d1cb1e5948468cf86ca8c170ad435545ff82920e4c2cc83a90aea17c421485ff0cc2182c79885b10c51483e1c983aaa41b069c0ea51e3834e171c8f152098e261b2a901c7070d9d47f60a486e5217d47c62db86a6a3d716c485351e18f8605248eac5c50779472e8e58148a39f02cc01051cd893e0efa8e5c6e91e4146560d39194a3931b9479a51b5894a1fa628987e910721fca8d9c5c7235946c636f8f36a33716642e0866b0be145e634785b723a945c60a485f10dca164c8e650f98b623cbe30186289c531b5c79a479b8cba433a28fc6710be112d6070813d023105268d98148876b01b48bc425b873a01b426183d083cf015c8b84149896a3cb479090f9096a3cb479091cf1e5e16ac3478f3903ce3c241da8f2f0bb205241e9839d04b6018c1e884c31dc6015c78885fd0cc23c848e591c90cfe) (ReplayFast.packedGroup 6 0x4220c1c1830a5146363c08256a097019482541d38ba6074a8c5c6410fba125a8c2c0e50529421603390849e2312347884ee389360b1477147878f0e0aa2222c041088a090a8c0c04107611816302821aa2ff166c2e0866b21aa00aa023c5bb008e47e2258c4b1095614a207bc0f703713c962e08f24a2eb01148c251738b9a46528b3c2a122cd45c62d585fca2df169c87351678b4a06e2211c4230741430614482e881ef430407b515f808220b289dc67507be17c2871c16521c544961b8903ea12f439c84b85f0a23706e414b86aa805700ac11181b6a21f126c1e050fb80ae0b1c90650f98fc2144a87ac515099143ce08e80eea1ab1d8440885f08f7316b426647398f721ce40dc50d380b6174c8ca50198916483a7cacf9501b64062434c5d510d143361a88387066e0902864c55323bd431e2a984c4a1831d443b250bf82060d5c29e8188a15700cc2cd85f1102242943b090e7036e10a410e8116a12b174c02d82490fe5421613185e1216d41fe3ed8022a0db01648e6506b8bca432282ec30d070d409e33a86691e313d7614482b89e9708642c84f3b81de008279cc6051e6f024410d4f358dd23c2a799c37507193cc629e8d649e5b10b486e4f2b86f20d02794c05723c53c9e34987b09e4b0ef433490be9e47439425a48098a721122016c02d10113c8634787b09e23168c9074f0982823c2a771d20d234a0efa768c32d05dd3a7e01d85ad04853a0629d905c9c530a2415d4d6586a6062243ecb7d022a2e72434c67f0bf9214e2eb9196908f14f40c3483fa3520efa41cc5b30e6920c603187d6905f00ec416c5ad23f1208e02991b2903f171c0e948178b3217c2406c6750cda3cea405d1a50981202621790dc8fe71fcc25a480582ca13fa401c725071d1fe62af85288fef14ec0c347f58a7215a23f9c7c30f7e074a3f8c7f11e560f5479347f187d20f7479147ef8bce0bb23edc0c501b63a723ebc5d905d91f562f291248fa301348ba47cd8de24352344c5c70d11147e2ca851e8f93177490847c7869a459a3e0cf5d1e951ed61a6906c8f5b01348d647a1873646323cec05b22fd1d4e02d87528f37069486645078de2141a384c5470e111e5e2d690f28f2b14f483f47058de21c120dac1a5036906e60d281b8874f0e4c1d343ad87260eb20c8c17b0321075e0d381d6839f069c0e743bf872a0efa0e9c1a703a507460d381d08e171bcc38547118de61c42386c6f30e191e3637890948e031bc438043c1872a0f02381c6f10e051c3e379870e87530fbc1d4478b8f5a1e5231ec8050c791dce40288028ed720143eb474b8f421d2a2b8c7f90ae11d6e3fc87c08eab20b43ea474f905a1f223a6c82d0e991a3641c868c8e6f20e43e3473190721e2a303c8470c0d0cae423832a8e37211c3e8464190a6190238cc8530f191c5e41887da883f20fc20f4003907e000a346c82f0d1915d640685748d33202c2ba45138fe6144a331c7f50a2519063f785128c7b1fdc28946078fe2144a20fc7cd083d0cae3ce832a80071cc400145718e6e000a260c05b237512d602d9026895b0e6c869449f86e64212243c6f70eb5110e37c8698843706bc10d43d18dee1c5a1dbc6f70e310ece37b871a839306ac0e443b187360ec21d5c39b076d0e8637d860685db0e741e8429583620a5212dc3a1090d090e1cd83b2847f155c3cd41498bc6096a06fc06f2155023619d833705cd008e06f8f29011a016c78480230f6a07bc1d58f2081bf1ed4011814901be3cb40b2921682931ed42048f2d01bf008c0a486e90dba1b8c7908f371e6a02ee26190c68047008c79087b51dc6052406f805901763ca20a1c23f0662090a08cc51908bd037e04687b500463c840a480bb817612b479640bb8046472a028c6530d05008e3da81ef1dc63c2431e80df1e5a050c7718f090c7a037c7968057011a05242e387b500460f4c2028f250b323c443448f330bbe1b743718f371e6a3ce43478713238d008e06f8f2d0f6a015c046839d0292171c0d38d65093e02ec0b48ed101c2008c78880511d3e03d41678f3705da130425e845108aa14a4799866b0492074c3b987a1104618fc2b886010d123cc41f784431e4903d602b81a7096a45bc8b9405180ae069c123805122de074a011c7b5007600d40118f2501ea3a02011c7b50292008c01d8f2507de462a05dc0df1e5a1ed402b808d073a05242e381a71aca04641678f3705da130425e8f1101763a7c22884550a523ccc335824903a61dcc3d08817104618fc2b886010be23cc41f78f250076110a05dc7b500ae023403180ba8233015c04680df1e5a127c3da8063029245ec3b7881f0eaa12d44108ed081bf1ed402b808d02920b8479b80df0dae3cd409b860b1da1037e3da8057011a0b8479b82cf02de0524788917b0ee61dbc3d0881f10461d54320811901be03847688037234e38a2320c1490f6a0b8479b840900c60e742e3849b07a2177c799866b04921adc320463d82923c8431e911a893f0e7424f87b48c7b3b8c7848f210292015c04687b5095b0b848d8449f893612841768f36875300c48c542e188120e7425b82ec811b1ed40a48f2905c202341f183d91e5a3c948c38f350dca1b5c790874f1e6d02361708f290f6a05240468f2107523cb436e86e31e6e3cd479c81ef05b61a3c31e8f0887533c44170808d1e42))) (q (q (ReplayFast.packedGroup 6 0x8c419482a895a71a8c56a48b7868a2124425884f0e621dec3a08383064a0c8c118809b1c5a1fdc1ab80f115421a7c15443cd95ae47f456b83cd026a22dc0d18ad906b240e429d8ad315aa0624831853301e22b7435282f1245a0a1c1878ab2a4cf1f8424948bb83c6456a45bc3cd15ba0f3409a8ad7117622dc1a381a315b20d6481c853b247a2b4c56a9063031214dc34e829705fa1e3407886ab109e48b43a083230706035403e8e468c3b188c30e8590a4cb0d8c648c5471921498e1b1870ca0bb0dc482e526186222a828fdc69f24712b5e1e68ac315ae274c8fd853b03422b628fdc3cd15ae274c0d08ad923f645a2901d0910cee14349018826a3f748bc56f83510316026c81c8ad30e4a2b7456d91fb0a6e498437e869d15a94986237853706a2210c42590410eaa10e428691ab1566497e1b8922386160e1a56bcadd062e40e45698ad50a6622dc45d922324be2a84352834b0e0221343b9835115ae03c41c38371156648de14382f724592b5e911903915a62b542998351117622dc0bc8189030a05d401a853b0142017c56c802108da047491b84d315ad497e1a88313020605e40c28175006a028402f802124bb06ec14582b8a44740e45698ad50a6604d41a89223052e418c29d8ad908da04d414b90630a762b6418984d1070e449491b837515661fec56f904124b7150c8d5522395aa2a8456e86a51542134481c8ad315aa14cc1a8834b0e022134911877301e2062429d8ad908da0c5c91bc38706ea2b7c2a1855ca447134429988490fc2124c23e8ad709ea2b6423684d1109221343f087730926142c2ae43cd83260f3491b8199145248ec62a903906b225144a0853b247a0624078810317b2317492d8c5709ea488a92dcc5308fa1a9429984d709261f84424920aa4b311f492b52238242488a92bc4d70d6e124c428870ca4ab14e42b2525383760ae2928c6390e1d493e2b585650aa21ca2918c6b1246149362d991f8a49718f44265249a0ca1c0291bc199246d491e14386a5245949162a591aaa34714d437691a30e01490e29d905ea4831dac219523d8a7648f291fc4d109ea315c62a8549022a1aec837523da166062401e80a101f6008291bc3cd246e48ee0cd8c58a4730a1c916c34b245948de1e6819314520d6429d9235831205b486c52338a7606228d4c54b235148c609184c8a3c3194c13350838e8220f2648c6b70e1928e6421878c879b28e41e6908306a24784648522f86a24782648ca39079a420c64883510a760624078810306a2388c6188bf3050e326465586a5069614d417b922d85521cc4915c8490e0132461a887230e4a32a44bf897b195640e4773853b1932324404d80a50142062434e853508de183c07880fb0dfa0084424884b0fc21d5421c85110926134426b8c9f24530484913c317244701f40bb508386a2488c1ba9082a44b411c37e522383363292910c1030579479e0dd82ba9c7b0d448dc43cd94720f3471e519d8d461bb271ec54b06a2066c81c8c93191a14cc651869d1c7a0e1c19b8371185646ac42a904524161bf45f686091f0706ec11e4e3d861a0c4c61591e717d9329e0788188992b0c5c4014c898d46325a5f4c4f521b10f3651c83cd17370c5c24f4b9980ce00821e6ca39062e0f325b8cba316e22e6c5be91c7241521f631c9090879b0d4451c838706e2467429d818902061aac39290390a960dbc1e686330e1e2154822887d17322fc45f48beb243614d430786fc97332e6464b921b069632225ccc6a324162e8c617827905ee3d9243ecc95191e2fbc65385330f190f361a88a39070e0dc48ce853b0312040c35587251dce028481c83cd016e0174032817709ea488443e8c9517de326c6168ca70d4a0454776487d9c7a18e45cc887d08de3baa71ecf8301ae38f2910c6ab0e4a488406a827901b621f47125221992a2fbc6168ca701aa1a9417b8e46879b153c29d8351070e0ce483a83370e4a062477380a101f604049109223047a06ac01081bf00fa489410185fd079a1172912c06f08b9488e1a8853b03121c9477380a101f6040481c82390c5215fc2d4802100fa0812265c4f50796048426552218b0e162c21280210306118c1e5825aa43f096c0c1519d947214ec1a88189071e05b48ce521d88de1f3290dc69d0d3e2faa644c6ff0e02183c29a8c889473064c51c9217833628f251cc193242e0d448f08a430a960dbc51f90391472290429b860f2436210c820870f235618e450d89fb0616127a90dc6fd0d3a28ea90bc193033628f490ac53b2401484e42687730ab9484617d86b923561a7427491cca41714d43c6520990aa411434e86fca123424438752038e3610e2900c72522d147f60cc819f13a547ee56d860f15a547d61b6836f1519479e8e3878ca11f423c15451e590aa41143c651e3870e0cdc11e51e186ea1c8c1c651db8a6a1a7438051d9a10e1c028e6c6ed23971cf442b51c7a10e46aa8ddc7e1091d46e61b9838ca36f03c48d9c53b1ac946c635e870ca3570da48d4c6b90e19469e18b838ea3471cf442451a18fd6216a3b5c76b10994666424873d0ddd465e4258755087146560ec82649dcf14ec84d4e2d8a76062a711c371061a0e2a710cee71c46016c02c8e209c473b9c71680571c453b9e025804d009e3b9a015c5a7005545660ae91589063102c418518f807a) (ReplayFast.packedGroup 6 0x6da94bc3db079900ae01985a7252e00aa94cc3ef07994a5e84c90e6a52b0e7422c529388aa099a948c3d907994a3e18a81fca51b08ec316528b80b61a22944c04f077d49e63019112a4af013c0ad807aa49f0b14260524387aa0f3291fc75b078148ee1fb83cca43701348b951dd809604e48ee50d5a1aa1e6a90bc1d9061e080a30dc61b0c4216428e5c1af035a0992846c21704d508ce2c085770d5908be119831f045d27a62a1854515a122de7eb8e6107b63fba1e6d08d13d20f3445b81931451471e258845aa223444490651978a6e465c93a43cd93d222dc1e6819924751de617e8778a33b040c15f50b18b6242c4315518580d2133a62dc5b903912d260ed81fc84db154c1e5846284d309b419b826896670d5c8c245078a5e484c28343cd969227a445b83cd211a2cca5f8c54906de11f429986a324ad2cce5998bf317b20d2462d8c5f18ba152c1b7853b17d2315c35b870d10aa41145f84c5b9666316c62e516b8e3e30b63288c2c98b72fcc5ec869f0aa20d2429d8be923ee159462b8c5b09a2184413f8c5521be14d423e88431092212c3f287e10e7a1dec91f8493183203c41bc8189030e0cbc04d823320c60a7c5c5926d03b21ac4173508d833222da782c6c724f12f2e17e82f9179532ae3558f9e811b07640468266995304840bb4ca18b5e0722646c53b17d1322638691cb05fa4672629c6b724d530b61bd83b296930c545a44bf38a7641825a4c30f16912fc68ed8c54969327a445b83cd03322d225f7c09b01e21fda5a4cb4916662f6460c8c5b18ba184429d869f21be210c3f2923f249d2d2629d8b4921222fa486c86cf02ce1aac0cc8bd918ba306462f8c570d3e1ae408a8f04969314ec8fb819916662f6462e8c1918be314c1a6869f0a9646ac8439274964f14e48b549e9916e0f344f48b2716912e7e04d818496e31a7c6444b49862e2d245a3880303362d125a4c31716922dc45f7838f0e420d4c8cf905d173e2fb45f98bf1179615141a685312356486c8ec4b9f8206062429e819b19462e7c6468c27841209c43e34bef96e20c5c5f7834f1942469c383872696e30c5c401924317dd2d260bd8c27234e1c943918ca906de152c1a4829706a6467c82e8b71169230b2650d2171951309e0cd8c26992f03ec617c48301dd309e18b817b19420e3c3908ca506de152c1a98349233e41745cf8c2b169308245214b2793d222dc1e68b271692066c6514b4386d60824058863916852d260cd8b45192618441a6827f23b6212c3bd9281173e082483187c7013642746464b2793d24a1c1e688b713d22c9c5a483530a7606240818bf3193203c482e8c31050e0d2417b86a305521cc442491db19552d264f4928316912fae0ec82ea969322dc1e689e9164e2d2413f83530a763b9c0c48c27013603c40818bcb185e0d2430885350d4a1c0c424884b0e621dec3da906306522df4154837305e20e1a5a4cb49079a22dc4f48b270c22325c1a688b70a9627a48d58855208a476c37f869f06a606240818bea992f0d342a5852b238e1c0a5a4c53b079a22dc4f48b270a960dbc1a98189192e03c40818bf106920a1c35c82f70d4642343864b4384ae1e0442c9260964f0d4c29d81891686040c58c9287164e2d2a56bc54b06de1af456b4b278a962d249058843208246ac82e8b26a50f1c8c8d35285869e0c4c1c55243869e490a941c35320b94a0618b927f86a64472933d267109149f631c9260a4f3048c174526186de152c38745678aa2159a90bc375070d47061ba903ca33f0c5c88e518d884e02628c2c103030928fe1b9903c93d322dc1e68a3f032627a2156c341055a039408450738b02467a821c371070d2b7e29b870294871bcc35c828710ba1c32520c69304b528ee29d8ad893d327a490b49fb89c628ea4f4c9e914823b9c04d83530a7606241a6861104fe410c425877b20c61ed44fd820706e62b7c52186f70e4615441a0838b076e0ab416a86952309410e8ed8a3a95bf0dcc2a58843208246ac9118a1a95b71bb48e5870c95af04543889043032128fe45b8ad70a762b6c9008a3e95b7064c45b4ad98e46470256bc19b032628f2559c09b231929de29c9168916f41cc56d88b7158649844e9927915b20c5c93e872115be150c53b8843208246ac559837123d929de1e68a7715ba0d3456b527d916e2b0c93091a713a549e664a89d2a4c341cc56d88b71586068490a8ad8a3eb14ec8b450918a7247da839c3cd14ee2b7445b8ac3212249841788611069a1a7c37f88490e620c5c18589d3156641cc0798ad4a31b03c40c25091879a29dc45b8ac3231a49e41c3837306ea424456f518d916e0d4c5615091879a29dc546820915ba18441a6863923ea424428187032092210c062877d04ad424631c870f21222164062918ca4f714b4271855ca4f309cc1c38373151947f62718492a0c708241398230916f0f348fe813503462b6429d906305fa22da93ac6150a6e1c12569c5370a0d22de53b827b15a614ec45b927515b949de2108448a4eb0d143088adb23ee2b7c1b183830f4a411456bd1db15a922de56e88b721bd1de6351834515ae1e941c18325064608c415487310ef12b5e3bb878915ad087e194821f054d49ce1a2827d0f6a0c94833527186460aa2937c31502f149b626b869d0dd949ae23e84d7095149a62a6856895af)) (q (ReplayFast.packedGroup 6 0x4912931c6b124c54f0e2d586a8a7832efc0588b00a6bb4efc9ae8c4aa77f1ae435d8cdaa77b04cc0b853bb8d7247329dcc59b03714ede1a28230a75f003c00280aca64f0704993530da61a4eba9dac3d322dd4cfe99f84ef09d2324a99fca5309ce28f2986d30d267d4ece30a8469074a4ec621b876b15a54c3e32e930ea75f4c3460f51df8ca6477a9d6c615197d12a628284a88443088437f52e3a5c62ce413f8c7ca75716c4315478b8f1620f29d4c5e50da14e9e10b918ca74b06bc0d68266a7470d3413f86110f6a459437f47118d7a1c428e2c6fb2389195e32b865b0b214ba637c92e88c0b155c9c792b50a32109c9764095812a1812342c5fb0d094e8634790890d4d4e7e8d084a4a73b120c294532b86ae041c995539b83960b9297bc3570a7a42fc3ca863125ee4b4a4c3c987131600829ccd0750a7a262a9cbd04523b54e5642191daa7270ae42dc82bca71f155c32792fa9f3718e49c791571f354e4638d87df086a1444247538f8c2218e47cb90931f354e061a6823122ca1c12977d2ef27022e4298dd2d726354e3617d91a2a7170d348ed5389813642729c3c09f0c2a08ba9c2c5350df94e0e0ff820500c242da9c0c27504e22ce29bfc5b521254de69bc870284a70db43be8252a6fb0194094533186ca410438c93310b9d4da61ba9368a50b0dd4390928484af0db431c8256a6f717bc33d53798a061c3a96bc34d24ea459496b53778bc61b329bac36506da312a9b9c6bb08fa135c08a84a8a6e30dd498e536f8bca1b329b6c3750e420e229b5c36b06da2c0a9b4c72126394d9e28587df09254d462ea9350a6cb1d543f084390a22124a901c46f04f20db431c9202a6c7017403082649177047c45d53618d721bb20e2c355038a4cea2f0c5e10cbd4b762ab83b3076e195496e4099814202629afc1ff0d020e3a1d0c61d074216429aec6b718814d6e1ec8e56a6b30a24172535788de10e29aac355020e02940c25353a1fe1bf29a8c5d70e394d3e1e1934d8aa611629a5c03501154bce2a992f2a693175c3665347800e02da9a2c4750bde19e29a1c36d192104be02f812ea683177483986cca67f0bec518533d86ea0e2a89ec20503fe018489e4623806e0afa0e3c623038d4cee052823aa0df13648375339815614f439a5337868e1c0299ac6c70e394cce327871ca663093438552f3a5e6131a997c5ef0ddd4cb61e18416a657070415c53298d6208fa98ec64f26394c9e08282b8a64b155c32792b4a64711a41d28436a643194498742cd8a564182129c2cd04a54be605592f8a63f00fc056531d8aae0eca126c329049a0b4298dd0bf18c9473e05a91cea3471a7427491a2a6331e2c4275317a29600148a353158d4e0aea989c6a705794c4607f810700414c3e2ab84210a7a12f422c530d86020be451052db8bf64b6a985c5b90d4d4c261af836115294c1e13a828117794c1617c8aba9e970cec1988f4a84df076c13753038a6a1c0a4d6c9ad13621642980c611169d0e8621283a0a5ff2bfc56f8ae4a5fb0a2c01052fb88424ad297cc53d03194b7636292dca5ef03fc01052f588f612a2979c52308b11a4e2f186d0897b1bdc86785290bc61a4c25e86d0a5db0624976818a9e9741f47a58340a5e30d841ae8abaa5df09d413d8b10a5db00f405652eb8316062401e9146a5d30a341a052e78af615dc3685295873e4a52970c35525c14b9634985908437025410d52e3850209ec5b152e1847a0aae1558340a5bf14d43088702a5bb1b042c852db83b2022410152d78c2a4b5a211c215084509061ac80ab0481411e307846f208e2b7e3078adea5b3070c10252d7813e08c296ac6470c961642969c35703114b462a9845e838f0d540e392bd842208f2324c6490c9a1642939c61124e51d161ec8744a55f174c957525787ca495a8fec52d23f9087e1a4821e9e4b0f7c792513b8b8a44ea318c0070c6149461b692509073108441c52218a824af2782c3791e09479e1ab9220a35b0d548f350198062406237ac05323591a3637a868c883f0e5c20f52c98a964b228d8c36923614b3e2a791dea57f153c95f52cd8a721cd28b7c03322dd16962ee85a483a7016c0e951c387e2470a788c0311e21456602f9158a4eb0d3493a506b897641aa833c34720cd18fe33385cb0496180431f4fbf9f7e1b5c36f86dd1f7907262da81c89d3f104474f47ef80de1fba965c1df00ba0802964c36f0e194b1e0ec915aa363151c8d852c58bc612f417648399072112a91ec35924794b0e0ee864d21154b0639790aca57f14e42b142cda0821c3c385850f059a173a876c337065a08f213bc27721d94af6269906ea32b0ddc8ca52bb86760cbc7c14b9984ce09ac0478b98a5730d1c8ed52b5a56a117a95bc04524994ad68a5806908b120fe0dd8204839300fc11c81c88e8b00a42cc85c5107e01ec3a38745214a439490784d7251120fe2e280290b3213a426f883f241d207e026881ea56700cc2d3920ea563017c071815d025d4abe83691a521f54ab625b86cea32716c48c952ab80ca04ca84cc5a721314aa61f583cca54f022c0b781fe8fe7016c3f9509980664262952c0330b4e06da88cc015223142668739099036d1fce2e987f2a54716cc020844707554a8620d83cca53f166487345a58c061c4c33e865e81ef169415280f6a53b0fcc1e6529ba0ae) (ReplayFast.packedGroup 6 0x18162c7857f26290b06160837b0c091a3e13d827514dd0b062ab864f210a0d5c37b907d0e3a181499080b501660b042ac868f0a0213ec0818b33097602b401a831502e11a3e39090850c0a4c840598f9102062ccc056803524dd0b061ab92ed0a321a4c94a828d0d1e4c44160931f0309181639083570c9e18145998f90a5bb309c53a4693a69e1a4c22c51978a6214bc2968cb2a10b0de432785570e3a4214144835702060c247c450858e423e462ac91288a4700149a344638a46118a7c4c2bd0d1e3dca7bdc4e314a13dce9c993129ed315042524f478c2a0d348cb4f338a9204540c84ef188ce4dea3d5c3630f563242356c58d0afa1ab2715ce2b20c512a6254878c9d130f242674e2ba6ea1dd2655d251210e2b7a227d0870e050ece143832a85bf066453f429d8136113a0afc15f053a42b498383531e65057e14e8557215a5064894815f065a0d5c1db83b31956177475684551f123dec7b98e8882bf506489482df053a155c71583b707a20cd40af831502060ae40dd937f217e4c047cb415f853a155c1e886591f4244a485693cd1ed2057c6558eac82bf421422a8f471f123dec7b9879d1de201940af93309c573e4475680c51f1132ae9e08cab1c553e46a0c9129053a42b47c6831502064fbc0c290bf262d3e3635593f51f3d3a2606b83cd0112390a16fc29d0aae0de41d98633215a506437b82df22520c3c7b48e891d5a4b949eb92dd1c560d5c144810327253a2614e855706f20ecc1db86c5058a42b422a8f891ef63dcc8ff8f4703be452c0688e889ee70f7c1ee83d51f223e343cb8f72a8330d4c799829ca82f17bc1e654138b721aa29fbc0d720414fd69fa93f718254fd634f93f4a81f0d1c82353d7a7ae0bf40588b90a7df0d6408181bb241206148ce82b926aa028434786a703620a24145857700421b449d6c07d024205c29bec19915514cf61a9933c9f374fec7cd8590a67701749a3808aa663452c0c252ff80fa452a972c8c90162242a955d13125554b8e898937ca41323340cc8954837b06f499d5143814a04040c242dfa73226dc4d8940f12a903a616f80e8a263005c00880b6a03741d497285289f37446400d80b69c572aa40588b749c23115420a4bc183fe07f404485fc81d303a434a8294853b0a745e08c8103322c0a5e0d1a7053a299c0c98b0295ff02d4134429d97823a7c70882f1178244a414e819906c60d1c57f93ef07061e9482292ff207238aa14ecbc122523844565830f062a307c5f093f3053928e69988a389c232f047088e9f98fe39de0cc8b009c23450c70890391cee06641408ae508de3e2273bd14317823844a09903918ca183c29b846f18da2b2c7c480d51cee19ac90492609cef40e4735901301123a7c1e68e49874a3f82708cbc12286504c7088f9a9c3f4fcc5694e11a5c638440cc836314fe1844715862d1c3e2b92715ca7f217e504455441878a7a04040c3411b823644c2708cb390c2238443168c651c3f11bc80d4e11967225444aa90bf17c242fc3088e49275a11d406280d101ae0f340448e111cee386c05380a3039202d40108e2b01f60a7c70f53ada17e4eb434f90b120414eb6308901a9c933eec23a80d7079a02247244f9b97824b8c9d6819914fe3e6c54a54158f5646c2a09cbc12251450e5e08c7d03322bfa5e0c38f17820c5ca0d4bc1871e450c71e941306162f0481c83172832505431c827908de14dc3079203243a19dc05c831f2099505657281931491450e8d3941322865054a0d4259822a0962a0ac27f071e0d341a9830b282e50548dc9418a83729940c98b00a8332a540c98a02a82f2aec0c98a20a82b18e437986110412094c3ba882520c6034433b5413871e0c5c89f52f986b24be2388c3690e21501e308940684170d0c154409d8416027411854118c22419a0c3c0a7030d503e1a3921ca81b0d1c38153318696143e82093310a1e46aaa05c4810a5103be24180ef067a14a287bc5e321ed502635886ec865708241a4832aa80f1a7c37f42418c4a0902382c34b0e0950162bb85b52705001e003801702110a769058c6c845b1ddc195829d0459500e849860327b54eb659c8c7f18fa32047cd8b90a6034c046608b650c26338a980d3ad0c1e4c029d6d3ad16c54f7e32e93ea815306f40545307a60e4f7c5c84cab8d3e32aaa00c1bf03fd4ffe033914aa7fb08ec30185b50c514fee00c8013016d4fe635d84d70dd94e6e1948285273609429fbc6a3199d4fd634e8c02815302a411d53f3a10e49129e6d3f3279a2f829f9c2fd05ee307a9f8c29105cd4fbe565828115fd4fb614382a6a7d707641bb908a890b121422153e98df20a4c1a0522d8d4a14d4079922c8e23151c38853e78c722b5a998c28726614f961e1841aa7c70d2c56f53e1835606b40ff53dfa60e09e463e53dd8c1e480a9edc5770cbd4cc637986b926614f668208c908d0f17ec3434c5b83fe316c10153d785fa2b2a9eac85519214f4e1b99222a66b0de499a53d18bb216429e7c47d09214f3617c8bd0a6eb410492842338d1e08cc3664bc1a6ea2e0c1b48bc0a797042c3588beaa793465419d92c6a2630a3c963409584ba025262dc03918b50a661948299045509661b486bd226246c212ac259064a09529e3d0871921050e2d7814285a70a1c42a88570f121e4439e82a905a604f437653c5a3ca)))) (q (q (q (ReplayFast.packedGroup 6 0x342e14180cf043a045c685545f9af6518402a8d1f00be44c4a2f812aa8c302241e6545b971602244fc455b83d607d42ad945a9a4f208c02d8d26a8b7514ca2d9450a8bf126c1dd545b80b61b7c6ea54539b4a016c6bb47c19afa016c6e4455b83d607d43e0855a96fb1a6c30486fc8f830ce419e82e709722df43e052938aca45125bec4b916fa516c6d94b7d89720b243748dee8ab707ac0fa94571e5241542ad9453104634c436f8d228ab70cf419c81eb03ea0b9ca2b9055067e517c0e88d772526156c5be545f83d607d4a2b8f2928be362412484551c09517e19e833903d607d417384b928b5156e25c8d7f0a42146c0448d7d0aca156c0ac8a20a8b71b7c36e8da89e5341547948d74897312e4927c16502593ca66c68f291a8e1bdc36f8d9f0dd2365417084bb1b22493c367545783ea07e4a2b8d971b1a1b946ce85b90dbe429c6cf46698cd236442ef8d9aa8af203c3d781f503d607e419c833d1b8236ac6c094571b9a016ca2d86b1093a1e74164911f05ce379c6a9877102ca1d6c88b849b256234fc6d5833306720e1ca2ec381029a2862a2dc1f903d607d44078dc10f5e515c6e6945b0fe63602a2dc1f91bf2515c6e681eb1b021be437b82491bea47fc16288448b3b1bec37c81ab073616ec2c843a78b3a122421683a6a8af07e40f581f50df6149c290851b03560e747018dbd28ae37e487b82e10b2616d42dc8de71be637dc24483a7085a376aa2bc1f903d607d41ce8dab0df61be419c833d03561ac417381530b2216e436d8df6878f091c22a8d2c82a73604164833f0672177c1338df504922df41e3808908122e044fb8de70942054c6a992b11a7d380e1ce8d811b561bec19f85270df2148419c851b067a06ac2dd840521ee16446fc82e70bbe0b241338df504922df26e0c6fb0a4e148428d81ab1b820e74a2b85bb21ee380aa2bd4571aee368c2e388170cea369aa2bc39d0df6149c37c85210a3606aca2b90f70b22177ca2d86df1b89516e8cd86df1c09515e2da85b928ae171c3728d86a8af147ca2ac6e51bfd37066e0945528b2515c122945b1af635e42cc913b1af9516e3f98db7102e19d46e45457a8b2515c6d28da30b3244ec6d354598b8a171c6bd54578df61bdc28f94570bba197c33088171b7e16946e354578dbe37146ea85992276378aa2ac6fb0df206ac1cd85bb0b22177470154539aee514636f8d889c07380ca27c6e90dba36ca701ce031b5236cc8c3944d8dae36c2701c6e51c06512e36f8dee9c07461c36f8e089b8337046d28dd123361b943748db71ba6461c6e54dc1a89636bc3728e03289a37048c386e91bd551362cc913b1bbd512e2e2866b233617c42cb944b212a35e2a25d0951aee361c37491871afd51266e68dbd07b633f2a23c5990b2e370a82bc5d30dea415c9525441844a06da8bec05909460f02181c14106053ff601485c522fa205a7e9d4411ff23f4c1f48ffc9dbf0a7c1508ede8f07016c12491730f060a0aa20d4411fd20f54805544187720f74a20544580ba022a88bc5d3222d510e7d683d71f4951067f083d71ff1201e1508fdc8c6f1ebc31b8806a87f2d5c30a8cb0a87b11cc2368c8e9f77008c81082a11f7550ee29d818ca87320dc99b543789c61a7429b86f108fa150493d87fb0ffa1f7c822848f0e021bf4190842b0c8150d61a8905ca86709f41c1543185e60e0aa17c2fd0f5550b61b78c9090bb1bcc104885d24a1499e90586a524cd4e9e1b781909c7738ec22e43a187420fcc1f38f6aa6e715249b952db861e4b6a3a2c04f0e89495e01392569e670d9c799411b861e046a242c0b3274d0a4e1498484a857009c0114b99a74a2e628e3c553238d49662a3925894870da45214c8986c63222a14c36d114d4b4625c92d0a6eb0e740d69374a84f393c1f58e6c85730aec8ba82b8a84b0d343805423956246c456850f381fa43caa10c5430a8a150457e4e1981ae031470c4ec19cd202f4760541f8a42149c22f52e58cfe117228ec553098d118e28e8462a5a301b41764f798bce16427b8cafb09a62bca71dd2d105d938569728e3b01b238521d0cf7107b63de210ac591042a0e8271dd2e51d7138d671d8e3307b238d2a0ec271167d2c5613a827b1629506e19a832d0575506604f8f46a7e3005c00480aca6f706ac9bd53ef88320e6c1d78590a7af14842938458a7830d3c88e539387e63f527c1c35506220e1c19b8f82a6ff4c440c4537b835e08f2879c48321e54dd62f3861aa68f16ac2d782baa6734ce41d84e0f89b6138c57640d39c1e38c40698e44930714bc2968982a6730d5c083804103094cc629e8448a62b06ac98a42438486002c2c8531f8afe162c31750f3851643ca98ac1ad03f94a3e7f6900107ce397a7bdc3790d824fc2157c4ed055d3cee0b481631e750abe26d8f7a85570abc1554f2b8dee0a24795468f8d1e4a3a989c4db09c631aa983c41503f6105a97ec06500ce4d6282fc271171d0b061ab907d25fa0d0208cc5570c9e0b041ab87211f22046482f52e5817e031c72f528f94ea09c454545818b022832937c1ab0c0b06c4302519d8c4a4ce2834c3571666417c349c51926490b0616087211f221a4c37b90688d271c841608f911666452c02e80670d25421627684e313ad41a61bd9069038e06ec84250f189c62bca842d0f1062a4672349c1bb251d) (ReplayFast.packedGroup 6 0x156c6828dd507b637122adc6f70ab60b241678d488d9333bc6bd83db1af108e61ce833d06720b941e985fb0472131c6c585210a4a0e7426786f71c1a0b242adc93f0d6e24c2263c33306721bdc1d3c3870e5108e66bb8d491b4a1e746d941f58a4214941ce84cf067a0ce417286f7125e25bc4bf86bd1b6636241638d5a82a7054c67d8dcb07b636ea0a9c15319ea0f946db415387ae0fc467b40558df21bdc9a440398df20ce437b833d03d607d402a803902a60b9411c9377074d12e625c8dbb07d637621d3c3a7067a0ce417285210dee149426386ce899b36a41f18da4874f0f4c1708047074d0f1e2668da4874f0cf419c82e5074e0f646d186f90dee1b943668a0d1b850e9e19e833905ca1be437b8da50dca1b345068dd2847300e402a81f5078e08e42ad86c9074e1b7c6d243a787b20e9a364cdd507b237122add1870ab636cc3728e088ab71b7ca2644cd8dca374a25cc3ef07ea36e224ec24917010f1e01c805503ea0f1c1f583a70b7613321e3cde30dbe369a1d3cdc50dbe368a0e8cdb50dbe38320a9c05507a607d40f58339067a054c0a482e7097207420e1d44f038507460fa805507a6054c0a480390386054c02a83d303ea0524a27803882a707ac0fa805500720f4c0a9804700be0ccc19c833d03a2059425d82e7070e42d41e383d91b4a36446bd8dd5074e34f21e3c33306720e1c19e82e71b8a35e46d18d8f1a760e9e164945c86070c0c1ef83eb1b6d0c0e6e483d91b7108e611c8dcb07ea372211cc3e30387512c6d4415382a6070a0e8c1d107b20f8c6dd41d19b960fbc6db41c383860f8c1ef8dd88387344c6d2415387a6201201cc05503ea07ac0fc86f71b5636046cb81531b9a016c2e981c300720b141648df903a217746fa91730ee21d6c88786ce83a31be437b859d04721b5201ccdab0df21bdc01c81d1108a37e436d930b1bed07466cb8d81067e0ce41338df50492074201ccd811b9a00e419f8339067a0b9c18186c90bba099c6fa8d97049236ac1e9833306720e1c1c08b8f09ba438c6f343038df21bdc2ce86cb047336f425d83d71bcd070e0fc81eb1b02054c6e681f51b560ce419e82e51aa61d4c163876f0f32365c6d586f906660ce41c383810606308c14b869f282637da0a9c1f91b2e07ac6c081f50386054c6c08dab1aa60b1c19e833905ca0cfc11c845504ce074211ccd811b56354c163833d06720b9419f83a6838707e40f58d8103ea36ac02a83d3067e0ce419e81491bf20b9c16481c304720e9e13281d19b2e36ac199833903a108e60e181f903d636040fa8dab00aa0f4c0a48df905920cf419c82e71b2e0cfc199845504ce07461c3838116f5070e0fc8d9703d636040a9c249038501560fa81eb03f20ce419e945720aa01546d58d811b2e08e46a983a71b9a074417084091bf20b9c0a992d0874f01540fc945703d63c8c6c041d180aa07e4a2b905503ea36ac0f58d811b2e08e46a986f90dee0744696824700a61bd40e7911f0b7e0b1468f8df883a307e40f581f500aa365c701839d28ae41546d58d810df60cfc29385210672146c0d5845504ce37d42e6824903a20e9c16490f71bf10e9e6fa8dbd1bce365c2da85b91be637dc24486670d062eba11cc0570ea60b1c8b98dcd039e070e1e38df480ab515c872905503ea07ac19c833d1e52370440890a500aa0b940e185c7104608e41d3805721f645cc6918daf1b5241b422a8da4874f1be429086f70a4a352468e8d51093a356c1d38d4d098e016c36a91730bba355a1d3c6fb0a4e148428d81ab073a178c87b859d0b6a16e46a58d551ab20e9c6a7449d9aa20b2424e87c08473208c2e382391a9234742ad8d5b059213043e0c1d11a9a092422a8d568ab70b8425a8d4c8473171c87d91831b660b8425a8da4838707ac02a945721ca351411c94591af601641de405583d607d4a2b8f291b82204485280550b7e171c0e1945880ab07ac0fa94571e52415437c86f700aa156c411920d058a1f0468585e31a3f130c36a4d0ba1ca41548b9920d058a342c37c86f71a3e1b542ee84b51ba1347e24d84bb077e344e3748dca9a171be437b8daf0bba1b5424d84c3077e36923e0d45720aa45cc0fa87c11a4636bc22a8f231b491f06a2b905522e6439488f8d311c0a115425a8dd48ab701540f5945721ca08e41de8d7a847307ac0fa8d7728ae3ca46e08811214a08e4a2841c383d60e7401c86fb0df206ac2ce85911af216e40e18d871e2234dc0ae914c84730e7437d85270a42146c0d585e305c243dc2ce8d7f0b6a16e46bc8d7d1b060e9c6c3405583f207ac0fa94571e52370440890a520aa1bec29386f90a42146c37b81ab0002156c02a839d0bc60b84261814921ee167436a85b9058a08e46bf8d792322361a11cc82303a2092411c8d2b1a4a464469742399c22036c6ef40558ab600040f581f528ae3ca46e08811214a415402a805b1a4e342c68f82491ba217742ce8db7253e1f042148f2d005a373c6898239022d347e02d945306660ce40e882c5070e0e04a2d8159029a372c69e84bb2561342e19f86f906721bdc122826703a21774162859d0daa36dc25d8dcb0752464469e8dd302ba1da202ac1eb03ea514c2ad800128ae3ca46e088130f0a204485290e5067e0ce46bd80551a3e517c12282670bba16746bc929f08520e0468586751af9)) (q (ReplayFast.packedGroup 6 0xadc6e68df3073a15be2da8590856f054c0f681e9004a05442df859d007206ac0e482b70df61be42e0856f0b6a16441ce84191ba225dc33e8dd68adf51546d642b7804a1bec29385210a3606ac15b86750b8636446cf8d99073a16d487b42b7804a054c0f686f91b2e37346f9866d073a16d493c8df483930724339866f1b2d0726293851b0c1211242df86fb0df20adc21681c925b216441ce841912cd0ade6d18dbd0dca370a0e4c5270a361824224856f0ae600a421690e70f66206430b815b0b8607246e98db11c12100c37484b71bd9072634e869f17e9056e06c8d9682a300940a981e903da00e437d86f9035633f46798cf7073a179c0a88590804b009401c815303da33f40f48cf30df2056c37286a71a05056e0a981ed0072009467e81e919e605462dc8c44804b00940a981ed02b500960a980250b3a17940a886e50dbe342c704415182a600942ce85e503d228346d9402587ce17140a981e90b2e00946c68da31b6205440e081bb0392165440b41c980522044852929f0852032c05f8d0f228e348a012c59702a607a40128745039237b415b81451ab21b7c70484bb08050ade1f3804f1ffa19842638e0a83931be498541518df2504a012c5971b86009409a8151028a34ec3b48d4a804b165c6e18d8f07ce171402783bd0f861d6c3a5881500f6032428f80251a2236fc69d82b70391165e0a981e90b2e1b946d1459782a607a41f385c5009e1ccc2cb44038df21bdc20145978b8a205c37285958cc224c2201c5e50d950ace37c86f70b29054e01c815319de35d406c8d7c83eb1be437b937682a7100c40790550072054c1598cf103ea17d468186d70dc6341467d8597058a0b6c8bd8cea8b2f1be437b92ad108a33dc8698d00880700e40a982b319e207d42e386fb0a4e148428d81ab080633d41cd85bb0cd217d468185970dae17c468290f7220e33e2334c67519f1156e67c83f519f5100e01c8153056633c40fa85c70806340c3718cfb0df21bdc36b8d051a0e156c1ec8cf70b2b178c25b86ca8ab71be437b881723361984680872906162112201c5f502a50ace0fa855b05660f9c02691888567156c82a880f0eda42940fa85c702a61be42018595056616742dd839b0df6149c290851b035619a42cb8dd31bda43dc36e8e088b2b17d434444038ab6415440781f50b8e054c0d585f50f3a0e6c2dd859d0cd216542cb8d9d1ba637fc06584030bfe346a334c80507f217c433a8668900b1bec29385210a3637246f090f722111e760a985f50ab64154407876d214a07d4344d4470d120fe41f98db88d13171c2f886891b1e19d46dc46898b8e17c40268029253e11bc6c98dc90d1202fc3ce8dde8fa3364c41191730f83377c6e4879d88aa34a22adc15303ea03542e3804d241a0b1437c86f70bea367436b86e31b3e365436692ad0ab636422fac6f90565156e2cb86d71b3e17746cd8f251b250efe06c8dde85670acca0941f78bbe37320fac15303ee00e467e815b9b2e03646ed415382a600e410141538f8207d401c83330a420ce419e8525035616bc68f81530be6175c2fa82e702b61e7426284c707120efc2ad86f906660cf40b08f728f3b0ccc19c86f7098e0e243ce8c3118521adc706479d8dee0be462f86b91c19156e8778a1b05f228a21dfcbcb18320bdc5ec415b835616bc68f8047098e08e46eb4153835616bc68f855b0f8207d401c86fb0df216742c881531b2203646e4415386720cf40a9802907b6056c173879d067a0ce417386f7077e1f442fd897f0d7224ba3e8c4c71b150efe164893f0d6e0efa3cecd9f1b12174c3ce85fb100a4254702479d8bfa24bc17d87d11c1a092433f8e0482b7054c1ed86f906660ce437b86cb0d9a126c25d8123058a0efc6bf815b10fe17ec1d38d8a877f202c88b41538df21bdc6bc85d3077e371436586cd093612ec16281530982469494443bf9af2174c19c833d0d62474416482e70ee21d6c37b893f009e1adc1df83e11b71156e3ce87c103ea00e40d58cfd0b5e347c67b855b0b3a349467a455b99de174c02d8cf1067e0ce437b833d0bae17541738d0504ce340488f82c904921dc42ad875b221d34961d18d1f19ee33bc37c86f71a4a341469381531a5b12ec3654d278ba6016c37c86f70d963b8c3664d2599ee33bc16491ff19ee0f5467c4d1f8df61be41ce93d09a3b1ba43728dec9a271b946f04d0b8b761be43534c458dca340a506c6d70b0236c23e0c7c11b4616743ce8dab0be624c62638db48f8300e4101803919e61f046d283db1aee363449885d5141924c66c68d771262283684a8dae9263201433f8db4900b1bec37b865f048a1fca3e0c6fb0df206ac1ce879d1b5616bc9e8479d807217ac101479987da376a364c3e707e636da24ec3d307e6011c6db41f5867a0ce417280390a421494101805503ea16fc2f985d50bb2133c24e84c71c1912767108339067a0b9424e86c9067e0ce413386f71b2235ec6e882c90492156a364c33f0672099c37b86c91a8a361416584a30ab6311431c8c428d931bdc88f82c90ee21d6c8be8d570ab609246a3455b97021adc5c4449d867e0ce4133833d05ca36346bb8d491b4a36bc16784a3093908e66e383db1a0d07d60d5833d06720b9401c82030b5e015437d86f90b3a164410185210a4a0e74267833d06720b9411c81f50d92) (ReplayFast.packedGroup 6 0x1c0c1a6819b11451f0e2a1800d0c664984387836d0ca6229a227c44f24c10a0e18b91ec84bb066c46b400d911e097400685890afa0e7c1cd862b26610976490800c803f218c353400d8b06162432f824505060e741cf87c30a9e116c131825d003e00341e984f9100215f42c486290fe6235c0c9889a8fe70e74441860f08de3fc43f98f56910722fc0c98882900323440c98892801b005400683cd130e2644234880112aa022c3a5816f098d261e00a800d100211d495380250e962552400c80108d211d44c8401f8afa160c00f800d003617f427c8987015a3a024c3c5890afa18a429d835920ea23d6012823c8f87160c2c4865f11ea1a9a014c0290f8525561ce839b1fc23fe41ec901282b7056ca244937804a0cfc199823c92430e7c1cd853d0156112a46ec19b11b923d64319281116b068c45a4283850644cc353839d0736105c04488638336068443148b5833622d2447c557073a00541cf801b21fa116243fc477287920061ce839b100222dc1ec882387ce3932400c39d07363f2c3cc8fee8e671d54400411982324c72356c39d073e155c39946a7988a255444791a7188a2554447899d0d5a26dc34e87211376208c1a986a70b06163482e89370d9a1ae47ce8edd01aa040c73c816913591ab64ce85890afa007c00a800d003626c4356898708de26dc411862910fe1a7480b46ad936e26c481c88f504fe223c4ce90bf12421a8c35685890afa18443158f9299d70dc41a9922298bf1ae47ca4c4586fa482260cc6a320e12f2e2f586ee919b421c93046a78d4e223e44781931199286e188838e941b420c377493f95be183c4258755086d1a9e90480f10d4e4a0c2c1858d126e24fc18b838f0e4226ec36686b9135924fe81e834f0626163449f49ad936e15f42c689210d521a7c17b8fc6927f0cd47b946a781e20d4c0c4853d10fe16242be86290a2a146c9cc89b7133a16342c189ad0d4e1a7449f49679cea03547c9493f88de405a497c347249121e61a5906524151fc695d91ac8f4313e41e6479d8ffa15723c2c70d0f0743442ae47698326067c45a46d390c6066443c46c98a761b4a141c28307990f6e1b9910485071b241ce82830f3a0f5c1f783e91fdd0a0e36483db073a0e6c3c183d707d207e40fd87f12886169c019828322ce06e47fa82970d590a0e1e983db0d9224bc3c183d707d207e43f8839d1eea0e6c0f98f530b0615f43b187850bfa3f4c3b486610d023fcc7f88249044a0a0a3c1c39d07361e0c7b580db1f951e0e1ce839b1fa60e6c36483dd0f421a047ec867f1fb619841ed8f6d125e07e40f987f11e9e08943c1492f8d9224fc1ee892f0f3a0e6c1ce83db03f6510c1c08f6c927f0e6c497839d07b61b243ce8f6b03f60e047d1492f8d920f5c1f4839d125e0e047ba492f8d920fa41f783d707b60e747f781fb1f591e761ce839b0f3a3f3c1fa8fca8f3b0f8c1ee8fd68d930f6c1ce839b12ce24bc0f9893f0f3a3d445068fd30cc224bc33f86810d92481c7f24a0d92ce0e6c3d0892e8f3b0e6c4b3892f07a6160c2be85fd12ce0f543ce9003073624bc1ce86811fa51e764b383db073624bc0f983d51eaa016c0fd8a0d03f21fc449f83d30b0616344c5875f20aa45cc260911f200a0b14804879d0c9e1b32506cfa707aa3eca4c5c225254925de112905692cf0e747bb839d01b63fb249fcf7d07aa3dba3f8c39d07361fc4011493186a247a2497c92f1faa0f64800492f87be0f547f146c9a00a0f547f343db8d920f6a43fc5890b0615f42c689ad1316183c4db43db873a0e6c1ed8e4f1cb20f5472f43db873a0e6c1ed83e107da3f321edc39d07363f541ed8fec908b4eec8d548238afa1634353480b8a9e4a52402c6b71f291ece2a785288f430f4c3cec5830afa17f23b4c39d07363f2c1f78fef09a23f4c1e9857d10d11b26364839d07361da23ccc3f326b51da63b48e4b07ba39323b4c3e907ae395a364c3f10d911d2e2b0855f20e91d1623688be8e67193c22c46d38dee154483a46c9873a0e6c1fb83e51f9519a624683ac8097012c33446898b3617c2334c027028a01ea30bc353237117d670a8ea7017a38e21d0c3a11c69178e1a686110a621c0a217c5b10da500ae217802a8b771684a2045b98b3644ea2dac60327b618a22cec033241d165e2f187a08ae736d43748dfa893b148428d9292878f07446fd42d98a4e1484881417f8dae1b8c6f182b31bb105f637c86f70bca0b64366400382fa05fc00142b79bf61b5c70541d78db236720e4c1c907c20f6c6dc41c999f20f5467a415b8d9233dc1ec8cf482a71bdc3934039a20e33e41f38dc880531efc0eb40258072054c0f68029004a179c2ce815b03921e6467e41c987e60fac67c415b99ea36f41fc8db8804b00a4012815303da00e467b849d1b9900a601480251b9206ac0a9856f0b7200a40f481ed1bb6344c6d341519a3a36c43718da8805305440a98025035600a42dc856f078d00a60a8815303da06ac0e482b70ae6179c2b7859d0b26056c33785f11022429401480d91b1d1656199851b031115ce0a88025078f03646c8402980523cb215bc151056e16d406c8d98856f0adc012815303d206ac1e3856f8df61be41ce8f78856f00940a981ed0df61be40d58dcd1be60e742f3856e83930544012815303d207b401c86fb0df206ac2df859d0392))) (q (q (ReplayFast.packedGroup 6 0xce41da82ef03ea08e406d8d7c8473090c11c80db1bc5090e1da80db1a9d08e60d28239077e340211cc5d100ae0b3c90687bf0dee092448289031712347c35985930bee15d431a8b8483eb0cf419c82ef004a35b40118d5f1ae2350c124866d059e240c5c281c98bee347a02fc04b03f6017c293852108b221a42d681c9079907460128d6d044a37f2036c6810aca1c9a02fcdc903f6035c67b404b80be37ec036804a80df00cc85287610b3a1a940dc406d83f6341c6d080d91bc9017e02f806d1bae01bc1ef8de480df012c037817d1b1600946b9859b00da375c69385dd1c0e4a2c6d0406f80da375c0378d0707ce0f32037ce0d079a01b46eb85eb07b207d46e3406d801a1bec37c81d100da37ec2ec85ad0b22002c8fc406d83a201b46f8806f1c1a17ac1e68de507f2341c0fad187056d07461e68dc703a237ec1f58de483a3371c0e88d0707da37920e8c1fb009501b60378e0d0a420ce419e852509a207446e3806d1aba132425087ef1b160bbc1678c2907de0fc46fd88311a0d01b60e88dc700de383402586dd1bf601b41f881fb1a0d01b6006806d00de383436e8dfb0fae176426886fb0df2148428d82390b22158c0fa42398b561b6470541d180de07442ec82391c1907460378e0d03a208e636e8dfa83a30034268806f1c1a012c37d86f90a4214942d691190b22090c17692bf099207d40fd81d083eb1bdc4bd89710d7213b4495812310f501be1e682b31be201bc0e8cd0707ee3792037c04b00de07ec6fd406f8566017e6f883cd07ea3792025c04b1b6a017c02a8e0d0db622d4705405f9b6a1bdc6fd86e503a24e84705404b83ea012c6eb87ef00be37ec2b981d1096e37c202fc1f5035a012c6eb856f0bce01bc6da80251ae6017c683802706720cf42d585ad1c16371c8b387670f6e470c6f890cb25a20ba2025c00d03ea06b402f8db5004a35cc37d833f0df20ccc19e804b1bf6176c2c885ab0b5a16a49a38e0b047238046d0823d0542089458c404b9b6a00946b9805f1a0e009c1f3859b05c6357402587470ec2147c0dc42e383ea0b8c0e841f5858a36d40128d7300be341c01383390dee0cf46c582e705ca05246eb84c10eda1dc43b0874922ce495c7058df10a3e12ec0dc88530b3637ea037cdb5004a35cc02f8d07004e0ce437b833d00de0b140fa83891b160b94093806d1bae13043b6876122ce382c429851f277237ea1c4c1df00dd07d619c833d05ce01ac174406f9b6a017c68386fb0df2148429281f500de01ac6eb8d5d0712383426782cb094630a40f0823907ce44642d68dfa87131be437b936e83eb0e2470683c703ea375a1e3cd8b1b6a149c29083b90ba60f1c3b890fb1aba019422d43c79b16174c1c48e0d1b6a00946b9805f1a0e009c37c86f70e92495c6f883c71c16459c3af905503a643ec6ae8065097634cc36a824f0bba381a1e3c6f727410e266c580491b6a00946b9805f1a0e009c164911f0eda1d848b38e0b071201b46eb83c723fd0e266da80251ae6017c68380271b16012488f876d0ec2459c70587710e92357402583c70712375a1e3d05904710e260348d330182379202fcdb5067e148419c833d0a4a36841c4805d00c2018c02f8d3304ca362c6eb8d5d05ca091c16388d71c1a133c2518b8087130e241e388a703e61be419c86f7067a0b9c17285d71a5922d637c91be914f0f1c37c91bf00aa38346da86db1c150f1e6da83c70a3f00946b9829705421aac70543c79bf60e241e382e11bae17140128d730b36368445391871b8e00cc1ec81b90ece1d843db881121ce17c428f84290cc2464c70048a79bf636d43728e0a87130e246c581f30ae637c21c4cdf11b6a0e246ae88b51bae229c95748b586720cf40e582e503ea072c01285210a4a13243eb81fe871337c46da8389029222fa1c4cdb51b4237c40e5833306720e2419f8dd711a222d470382670492229c1c08b8a91af009437c86f7269244f2468cdf11b6a22fe3708e0c916b177469388a787ba37920aec03700be057404548a3865a062244dc4210a9e1974867930f259e116436286c7016a0bb2449c421089a4adc85c488f8dee1ca200dc10324a5003600d800c8d4f1adc644400d801a1a9a441c32f0311003600688b490fb1f843e9485d8d3a14d492c480b8e5245a23c1c51b0a4215a23b4c69d24b11d2e13c836d10f91d1639391a68b070dc42c146d3860a4312364c373211516368178f5f04923e722c4c78324b5160e18290c08afb496c868927a89b70db442e439d8f1a136c909401fa426178a006c01f001a16242c1857d073a16341a9919f0d91007e00d801e8d933e6c22e46ada52e398a1cfc025004608946c9439b867e23d200dc00d101500561f683cc801b003400a86a70a76480400d425da10e2b4a00dc76900361b4a0adc53508fa03cc933401b803600543538bf3226613e427a86c909a225144bf896b122a25bc35b85471911006e00d80150d4e14ec899800d073a0e6c33f874b0666056c0b58188803700548fa86a6802b0034329825d130618cc3a286ad0a860e7400a839f0036220c05b885b08b61dcc2a9855d0336383a441d26128521c3a431c30d093d1d1612e819b0e891ab600686ad11b9200628a84ce8fe70e947f547c38b3200cc84b425d873e0e6c998800d0c4a182435688dd04ba1f0c42a90450a62) (ReplayFast.packedGroup 6 0x176c0fe405f82fe01540128333067a017c45a82ba80bf05fc025805506720ccc1c3805f0939045e37d85a90c51017e417804b00aa07dc19c8333070e223c340851b0a4e112433f852108b2009419f83330096223c340823d0cfe1bdc39585270bb2018c41884f51c76045c02f89e3162e065453841f786720ccc1c386f9052e4f0c113888f001a0a5c0fb816b006e1bec37c85f30bee164400e8108844f0ce41998387093907de01281f71ac635bc1518d3483ef350415082a51a7107462d481d080bf009402f8d611a1a08a46cc41d795d20d3453c41d18d0218aa0bfc0550b2a07440c6802503fe35a46d58d9706660ce41c381d702d60f346f3822702fe08946f985ff03ed05fe6cb8381047205fc0fbc1f71b7908e628d9061162d089e6cb80cf1a2d075e01b8061011507460128d691b5606340ff8061053e34fc0e88dbd079a075c0b58de703ef0fa46ed41d7804a35a414f88211a7d07460128d6905420a7c6fb91751a7d0636012820482fb022c01b818c80db0c443554055879a01540368d9700da01540be8d9307ea36520becd9302fa0fac1598d8f1b3e074437c91f083a31b5c6ce41a78ab60fe41fd8dd882fb365c6c983df1b2101b60be85270a424384025805500da05f40f781a70076009495341a78076022c290851b062e4a4a0bec06d02fe01540258025034e075c0fb817d00460364676417d804a1bdc0e88039169608040be8811101e1d84872879b0002009c8ea8cf682fb05f46ee8dc90ce21714344417d8cea16e434486b502fa37520fbc17f0df616cc315867d27ad075e01281d70bfe07dc0118ced019a34220fbc2231a2a036467441d783ea036411341a780da015401281a703ae089c0fb8d69044a37ca113c02519da089467f41f780aa01b40d381d7039207d61cf8ddc83af0ee401281d101b6008c67c802703ae1e6a0e8c1d11bb5017e01281f500be35aa0fac225044634620ebc75f20aa075c6be81ad0ade16dc0fa41d7809a1f420d3c17f004a1bec37c85b30c5618bc9ba820082ff009419f8333047617fc1cd406d80aa05fc6ed8dbd00da069c0e8c0d919f9069e19f8333004a08ec10e8d690b4e00cc0f78d81036e1d7c3b387b7034e37340a3816f02d2379c69f83e92031069e1ea8f22828f00d4031808a80db01540bf8dbd1bb601b402586f7079a0f541f683e91b9a33f46f3816f028e069c99d941e834f19f4a014147867e0ce40d3826b239619f40a381d6834f0cfc19c8455226d05fe036804b004a1bec06d80231b7200cc2d381a71bbe170433581d102fe466c3e1881108521d8431781b90b622dc46f0417f86061be40bf90db1bc1074601280231b7200cc19f8333043a08ec3cd87611022466c18184b907e633e401a806302de022a0d3cdb9004a008c37d86f70cfa069c67c83f303ee08743169403275610a41228de122de1ebc82a881f03a107de1f9867d004a008c01986fb0dee42643cd84290ebe16d43149055048a16c440f81f59bc2074636b81d0834f075c37d8339034e051c2bf91cb212618a422a821d08520c0c84c41d7804a0cfc29383330a36112c946414783ae0cfc19c81a7028e003401a833d0a4a023c79d808a83af018c16c41c987f20f320d3c6fb0a421bdc32f85b50bbe1abc0a4c05d2295051e0f7826480db01b406d8db880db146c293844900aa009403681490b7a069c0e481d7004637840a3817f0605075e00681c90ce2009437d86f9085a0fac647814712c61a0c6b785910bba1b5c6b841c9801a009419f8333047a1bec37c8d691bb60894216867316822d4447783d50d0607dc2c841a7801a146c2938449004a0cfc199823d0df61be42df8591034e35a46ed8225085a23ba0d3c1ad0b86171c0e48d7d085a258a0a4c05500da146c2938449004a0cfc199823d034e05242e185c7039207442168b41044a35c40be8d5e83a3378c0be8d7c83930fac18184b90566378a0d3c69b004a0cfc199823d00aa0bc437b8d691bb60894216867316822d445a983e90d061bbc31988332082498453c41498b3e146c2938449004a0cfc199823d0ce205241ec83eb07e6008c1cf8cf900661e6c3af876320aa20640d384311a2a045c69486f503de35f20d3c39f0c3207bc3e086f51af90526338859f004a051c011842d004a425c018860b1a69051e338859f0066089486a406d804a37746b58df30cea00cc2d383eb00da051c40b88110ec2446a0a3c5c30b8e3e540be8d8280db00346f980250df61be42de8dff00da16fc2e38591035a360a036c0251ad6169c0198817102242943b0859d0d4606e202ac1f100a9017e1138d0880ab012c37d833f06721bdc02f806d00a901ee1f883cc80db176422a867f04ca197a02ac1f5004a0cfc19985210672146c37b81fb00da099c11e805500f634046f58ddf1bfa07441fb867311d607245a3407b828e00940118d7d1bba0894124866700f5051e012866d01b233bc6768cff0492089403dcb1311be072202ac1fb004a1bdc6ca8d751b2635846cd8cf11b32173402683f70c0216840608d2100d21f5c02a81491b3e01ec0a386d90d7236744bd85ab1a3d051e0d3920d125a30c43b686b323ad01ee37c83072786075a02ac0251ac2009c0268d950a4214942648d4700aa051c162911100f507d619f8339056607ec13381f51b26035c67841f5867a)) (q (ReplayFast.packedGroup 6 0x14d434e84d72871111e2cd88e48593067c1644339850e48b2164c1a311150b1e2a1870e83eb06b40d791e0816f147c4ab827f11cd006600c8311016d04a609481d106723ba20e8c2cf058e3cfa094cf67058e3bba05bc1ab03a20cb4302801983a20dc41b9812912060dd449e88e503ea02dc26685850afe06b42c781ab0d520b241c2844717820062223c2c90e4a066c49942c9869a06b40d58f9f1ec2165c12488cd0dfd04a626681d106e60dc41ba85850afe163c36686a902520b2448082f70d723f1c1c29030859304a42bf858f05921aa426681d10b1e0dd41b885850d9a06b435c90310b1a0e1433f93e0825304a40e8837306ea23fc1388910859304a405b84cd03a20dcc1b883750b1616142bf858f0cbe1b3435482c911fe244413989c08593162c2bf862b0592237c486861118bd0b260d682238d721632094c4cd03a20dc41ba85850afe163c36686a91f3a06b47a18013003a0b3c1648eed1eca0c5c09441f5899a07441b9837106ea227c4528271115a23642c2857f0b1e1b3435486b91f3902de46981d106ea07d44e24019803a07441b8801302520dcc00c80b706ea16142c786cd0446064c4384223835a02c4111827103262192111cea11d560b3c74c41f583a20dcc48781f50de605ec0e8837106b6249447d83b3127507d60e8837106b624ec42a91a883a315fc2c784cb0dee0ccc81f86a90ab607d41c687270cc2133401583d30b1606b40d58d6f1b0e367411182251a3637fc98f81d10852111c6fb8dc30b8e1f0a0fac4cb06660e342ad903f0afe163c26586a90b161c94315859f0b2226f40fa8673099a36722cfc57f0b1e1aa42668dfe8b2315fc2c786a9035618442c88d6f044a36722add03f0afe163c26586a90b16156c6ce8e0b0b3e1c9431588f71bfe19cc6f0459fa07e15fc2c784cb0d52156c47d86f711fe382c01588e111e21c9c29885430bf61e349f08843061641048d588e48b3b167447d88f70c1e23ba2cec59d137a184c4c9459d8c2a18444c6459b9276184449c45979f3e089479e4595835e06c41a883408b23248c34f89bc8ae7247434f89b28adf055409f8ef48acf212c427877b0e824edc19283828ac7162c2bf903906b218a49bd451f84f60a0447b44cd8a3e1334492451f8d3e147a2adc8e10d3e23ea292c86d0d3e225a290c89b09f244e228fc6a31341133634e891889970d4c83e44c98ca21c72135c1d92189089e135822704c90e6e012833f073608ec33e8228898f154c1e186ae8973045417b86bb06ce416a250c28906120af21e8c6f10a6a181a1cfcabd073e0f421f3c343285d0e9e07892d2873f0f9c61e853b074e313c1cf9168874f0e9c626449d8d4649621d3c53b17e62f4c9058be91886210c1d38c2106c64f62224d20b214649ea1d3c3e7157a0e9c627928707a10e9e1f38c3d157a0d4c49c836f0892311c29d818917e631340788bd30a6a1a9490592591086310c82084f525921ac489c84cb074d11260cd8abc887b197421e43f386e640fa1f3ca2303262af21e8c19b188d04be36186bf00a90026097800921c508b61168704878f0f0c28e40b384220284059918c877f15443918375076d0e9e0fb8b2f186e14ec6138ad3170a210c8208abd24c218cc0cc8c2106a60dcc97692eb21190e7e3918c2103322af21c4c55507a10e0634f82fd28710cf629d85668597196432a8054804f009c026929b24190b1e16582c71e890ce677782c91dc90216042807f00410c0e1ef84790fb24752006c08f007a0032171c05d235d0b6670c8ec0801b003482542c1801a4dfa10ac00d04290aee00682c0856f003498842b3801a195a151c00d25ed092e00692d4848700348e74239801a3d2a114c00d1731089e006927883ef003491e41c3801a18720dcc00d0c91031e006861a80bf00348894055801a1642010c00d0041012e393815e8057015402f802b004a08e201cc0591e4900ae1e6802b007201848d785948073012c02a805f0056031c01c418da78e4ae20a8c47d01bf14d493340c781be1fbc25b85eb035a15bc0a885b3018e0f320a8c683098d037e19e87ef096e0ce42f392d105d2037c32984c6818f031c36f8da307d6369a063cdc507d6378a015c05f00aa1bec12181ad0056070c0a88597031900ae1518243035a017c02a802b1b7606342b781b9102236548cd8deb08aa37640638d2a837300946b380330b3642943b081b903ee16c4113418d8df2148437b85250faa070a015c05f00aa009401586e91ac500ae12182a300be015402586fb0dee0acc6d18d8d031a00ac11486610cd617846d742299b1a368c114824b1b5e0adc8bf8d0e849736346d18025067e149c199851b0cfa369c6d6823d089208942168b4084531bec37b85e1174236bc12585c122fe348c8558d0e8057363419983390a361bdc6d386750056343c15b865304510ade6d7941f0b8242aa0c6c5eb03190ace374805e8547015402f824305461a6c0a842a3835a0a8c6d484cd1b620fbc2b785b71b450a8e3748ded097200340d686fb0df216dc2c885e50385090e02a802500be08e62f581fe84530e1c86c872c844f37a47968dd883ef36a41508dec82ff05fc0fb8b1b0c1e2c820fbc6150c222fea0bfcbfd1646184c60a405f82fe017c025805506660ce437b81f70bee0e9a0fbc00d004a1bec37c93150b22) (q (ReplayFast.packedGroup 6 0x166c4e3465585662692315c4d10c5613d432a88850d9b06544614655833e166c44c462b89a21954315859b135118ae268862a8d13267c2cd89be8cdb43e4248466989a213d4315c6551331163639491f488cf19642c6862b134617bc1c983950a66139c23383fd0e6e1f4a32cc321079918ae1c983970c551636190858c88cf0c844bc846707260e5c21984350c26026c85988fc8caf1aec7dc46258bde0ff21dfc4f30e5215aa190c321077e2354461859b09ae13a431288c68c570d1c29b862a8cab0d8c317c399072a18ba324c6b7273e3242317c6b71922151c9cf462b8c1e490456f4625991a2182292c60727a9144e29287e7094d0c8619083bf147622ca190c3bf11aa0efc46d8513064e0c843128843208218aa289c3bf0a76167c4638513118518ae1df853b0b3e32444634625877e476c46145138a8e144a30fc53b0ad1144e29a84d70a2515fe2a4817b07320e5c26c83d10afd186e1e191f3269d15fe3f3857e8c071bc41c98399072e14d434e918a8bcf19049ca45dd8de205ec1cc83970c82181c4218855266e1b6496445cda69e1c4c8b643bf877e44ca2cec17b129e2664391858f0a9626aa2cdc39307321a7429a910125710efe26884f309f2064c1df458f8a6a144a2c5d1b70921161634e8535091d144e1c98399072e1bc434e91bb0a2515fe1cc8395021e129a1dfc17b07320e541cb8887110a15242bf87e7094a1ac435b889d077e21dc44c86f1257214d4925457f82f60e641cb83d1113114161a79114892b12542828498804f0b3c01345738aae4cca2b1c1bf0bee081201fc211065e0a3c11e907b007e0082292c3970732181a046c3770119133633c882b24c112d617c82fb05ee282a22bcab10336307a223c0690fad0b2e01d841110590b261a29432858314c48f2925a81ef00cc07b42b786ee0c2c04642b38a7647da123c3352101073e4128827208241149bc40538a9e4862014c05b005212d2006c24700a6073a005c00b0019021600580848547002c165412f801604ba125c00b0581085600582148487002c9f7422380160ada0fbc00b056507d600582a28387002c12541b98016090a0d8c00b038506b600581b8818f002c06341ab801607da02ac00b00a90086005802081ef4acc2d3873880af015c8de40b78016180c2ee8457203500762048840803300bc07b401386da4142005c525003206c4009871f0016166a009c00b0b0a15fc0d6858f0356158c5e0872f0b9a0c3c29d86a9099a02dc2bf858b0c563e4c2238be9035a3d0c2c28013003a163c09986d11dda0b3c7ce4019803206c60d8857f0b1e173435484cd1f3e036c81041b180160b2200cc019001607d442f81ad035607fc33f81fd001616142c781b10bce1cac29d8be90d96088c17582e722b2228a111c00b0ae60cb49d282228ae714ec0c4816b21b107d600580190a4a1cac29d9235065a002c292872b0a760c3c18a81ad035607d4111867f040205bc86c42238b0a163c366857f0d5206b42b9859d0332257c4a58907044624a22cec199122515ce2c2858f0d9a06b446c88ad1152230411188a48a4b002c42f401980161ca400c42c9a3ea0b2200cc57f0b16158c315800b00323e5c2ce8a770b3500662b180b7001715fc00c858f0ac6187c18886a9062e08740058525099a3e7a292c57f0b1e1aa400c8725070a186c6ce8525034215ca30fc01906a24dec0d681ab26bd095e10482568c3b1844824461b86b241f230cc5312426482a305c3551e5518168ec942c87d73ea47e183eb1f6d0c8e17e834720ce437c191908e8b9b0d5c2e645ff85fa24ba2f3c35724dd17960df92bc8bc3076c57f45df851e30ba004c1650011170e24d91dc81ef038407b45978c2a4ec22cad3970ff9164601886688adb0fac3cc44c986f61322265c3710da5108e2a593a684170cdc105439b8c3e108a1c6c0251ac10b4e17b82d286ff0c8c9cd42538de6094a160c357058108561258214867f0d24a0342ab84fa504214cc5a92809093618e829884930d941264241804a0aaa11cc315264d082e19f8238835f0844120400b8492170c1c6835900160074105925f035e0dfc2658e3c86ff21ac0c988a4835f06bc2ef891112061644484890f1202482c42190410bca469a105c20b120e0664452420b8416217a164c2c90ada2542105c59b26f6182431285950afe163c29d8bf303121aa426680f111a60e6c1bb88ad115222c41bf86ff10921cc4105439b8016007483e839b1c1516562cb81f50a762fcc1bb8189099a03c42ca819912b516560cc8947122624a429b923689970dcc1cd8594871b158c2e142498b86158c124835920724dec13a859b0a76062412293fb1162251c05880db01aa217c2f081691c2509261a8937b0ac6091406d80c304924fec7618681070a4f82124c1ad09960e3433e8ddf049235f22f2c72524b6242a0d7c1af03621bdc1ba83408bc315fc2c781ab262a4f8493780890d02244c354894108d23eea2efc595126e06b4364867d0c2d176e1bd83408b9b0c5493745c3913e00640cc88e68b7f0dd489145b989f2436212cc28704b116de27c856a8b630be43d5420b85e60a1c105459586e616522d0c5430e95167e27990d884471a8c111459b8b2e22c40d188c88b2f066c0cc89508b230c4c937458d88ce0f32135c30704d5156e2a8916a8a3f) (ReplayFast.packedGroup 6 0xb2419e89b5067a18f20cec19d11a90cf619e83ff11b605ec2a2858f13490ffe19e819b067a0e5445983ff1186161434e87e11092178c87488a10c1e40e445e43b7876e1c74327872e867b0b244dc833d059213549b489ae89ab0b2426a857f8a6a266a26ac2c913360b242c2869d0fc22124a1286fd11e6183c81c8988872b0b240d18394832f065c2cd86410afe13542ce85410c5e0e4c1cb81a3129211b42ae85070ffa23a438d8359173e10d22cec4d50c820b2419ec33d133513562bf86410c5e0b241c9839723de026c32c89890b3a10d423789af26d226e49418547119624d40bd811509a91676164859d133519662bf86410c5e19640cd88bc8cb315048f7809b07260e5c190c46d064115fe08186410afe260428989168aff040c164857f08da066ca1b88c28c830b244da863d83362352317c2c90a6214dc4c4459d8fa61f842c2459b832e166c461859b11aa42fc28988aa8b37066c16489b5059242fc2bfc91f1336144e29a86d8894f0e4c1cc83970a5a19b21cac1991195065e0cb82c9111a0e542968884872b0b24446854107320e5425386b11ed222641cb83990fce1bc42bf44a79132144c43986f1059222342a08399072a166c253811510c1144e37882c9111a15041cc83970a26042c430817b033a18f443b884d0b061e34437459b87320e5c3f3857f8afe181a289c2c9111a1504289857f82f62182190c55d0e6610d20cbc3210afe065c461458b8d6e1d3a2bfc3210592266a26ac6f10e811246396815e86430c8416481a111950ffe9b488ce867b0b242cd8952864315fc164819713690b261ff8321059218bc3b1833d0f3214ec7738d65013603c4382839307320e5c2c5432789fe15aa190c2c914ee16741938547059218bc19e83210cb212444b284d50a761db445e857f110112462ce83270ec60cf41908393073219040bd86630fa61f8429d8d65117203c426a84908cc718bc3b18393072e1d22320c59d064e18bc3b18393072e19043e787488cb31d8c1c98397132a3b9c04d88d5086a05ec32087ce8b3b0b2419e85330a6a29dc4ca43ff859213442b543278de60b2419e83ff0daa167429983268b3b0ffc3b188c702f63b9c04d82c90c5e0e4c1cc83970cc61d5421a832794ee2612164c7630e460cf429d8d6501e21964164832711b605ec2a48602864f0c9c164c659067a0ffc16483210b3a25b2193c33d0cb214d419346598ec61c8c1ff832113521d844e3462f867a0ffc190862f0a6a19643b089a88cb31d8c317852b15b20cf429a89c68c5f1d8c19091f50e4618bc4be84750cb118be19e83ff05920c84317896d13521676273859d118d18be19e832789ae19a4193862e8f3328ec3b1476d8ec60cf41c98399072a35941a980f11c4612443ee87e50c8212940bd86bd115d1d8e164895d05921d8c0bd88b28ec70b24459833d07fe0b244a78321128613542a4858e8c830e641cb86f30a8e190219ec2c9067a2532382ca77132d0cf638283ff06422694391928709fe0cf2382c3ff13320c844b4870511851d864bc88d50e0b0dbc382474f85fe1bb23a0c5370a251b561ff85470a96231a369c5ef0dd519a63798399072a0e5c2a386b72369162e299843510fa12421ffc6cd09ea134436986d50e82162c4c0888107fe1f143ef85851329189607884948b171d0436a86250d9a13d42688393072e162c44283ff0f8a1c6c773809b086a14dc4d1458b8c4a1b342688393073214cc33487e30b1519a636a862507260e5c3344749886a1d1e04d8ee68e831b5436986250d9a13441908393072e25944b4853312f216143f186698cd23b9a36ac6d306421b543a0896508de25d23a0c46908ea263a36ad2150c491b4e36686d309ea22140c988c28b0b0e4c1cc85848da71b4c36684f511aa064c44c46d38c4a14e46b280f120721b3427a84d107260e641ca853509221f8c3f0874f10921b543a086d307fa0ffc0bd858f0bde152c448889d0cb24dc23a0c321271623b236ac6250a9a0c842b48725271623e423a88ec8c4b1b3426882c906420e4c1cc8943129a18944ae85350d3a123c3f088490daa25642348949233a509447446d585920c8423a89428c4b1b34164894d09a222cc8fa895d02f60b24190894307260e641ca85350b1e1a742a5848f12c21f8c38f874f0c4a2562369c86109de0ffa366c54d22b919a63aa809b0869196639287231385144e1cc83950a25119e3948a7685931b3432c84670daa0b244d2865908ce1b5433491328d9b196423386d5110a119c32c86d50d99119e29d82c90cb2271c1b1870513522fa436942c988ce0b244ca82c908ce19644c086d589ce166a164c2c90d13134489c42c985921b4c36a87cb0e821a24164903911fa09f41a28bf3124e0bf41c1836111a91b5632c86890bde0e4c1ca874685931b542cd82c88e734d442fe42c985920c0417e891b217e2212164c3610cb21a242f78393072a1ce434f82c90f521d3c3a3c47507f90b261b090390592065447190bf10cd1ce61a385ef07260e543778835107620f4822874f0e8243ac1fe867307051a2684885390aa21a242b2470589ba18ba36cc3930732482c352910088cf119c89946d58b36230a344c4d10d110ffe1c9839500f20ffa369c899032a235232ac2750c571a7c17e8537125d119e26884670d1218ac26886550566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe947ee45138a96144c5d38c8b0c7217bc23a84cc8a27183c237874b244a17bc5ce447f997a303c66f8c9f06960aae2f79046832f11fc15b872d0556065c2ee8bf30ec511fe23f82b70e5a0aac0cb8c7b1592152c0c3853918f6153c210913914ee13e439486410056194c8ef88430a52014c05a81b920824b143f780fb01da03ac8d581891da2307223fc2b70e5a14ec5f98bdf0d3e43645f98c6309f231ac3558c57074a11a42568fdc832f11fc2ad852117e6065c3198603068e144c90e836115c5065e5f981970c072be465c8c0d06c218aa0cbc513064a0d840cb8ae30f8e4fac53e45138f52183c0cc9067154d11fe2ad8c7708fe1484631447f97e62f7c1a5853b0f890aae28982ab0e5a0adc23f8bf30c061d8e3b1853503322bb23b1c1990ec51ea63d486258a6a14dc65645138e5a0adc2898c7b171e14ec564854b01621894631818720722cdc10480130a9e4364210863309f21f4695a86d88c4b2fcc5ef869f0a7614dc613878d166e212486c83590fc2134427c8c6b0312315c1d286248a270aac23fc2b30e590aae15b872d17e6144c3e8819908fe2be455382ab14f91f465f98b8f18ee2f7c59b869f04124e8c06887cb8d563e12289cbf320721f2c0cc847f15da144c55347cb97e614ec63b8bdf18c60d2c3e2d0470bde16e462b47c38d3e1a74600472d8f560df439687c1a5020ada3dac5f7094e485a3d5c7490f56066457b47ab83461d223d4c57f17ed180e1b186028f370d648a147638afe2a9a396c7490e5a1d8a3ccd1650f691d8e5da86f1056e332c29a8af702f60dac058876316ba0d34104869d25ae32dc29e909d030e42fc6b2809b0146302c07d93810042184466b936919b6152c8ed8a43108631043be85cf06e20c3408f837e8ec72ed457b80b1056e332c34e87612506310436793bf1d563e7495586ab06262ccc9ff81288e5b066c15b876314fa2bb4707834d0d3a476c396884d0a7a427485f87731aca2a9c35580f101f6037c053850b24f601f406b8e3e8f0b1ac426887848afb150c2be476d814e42723b1c2b70a6240e4571846d1c1e1d84a108afd0aba1fec820925b25062ae23b0c375215d1d3e236860f0b411d2663a819b15911d063908c2c8e731bdc210823f0aae2904294473386f604622c7c58f15f91cb65498ae3184e29f238dc10302e91c1608080a523dd0ade15b8a5f03262bea15bc705056e06644ec4705833e0ada34cc6f91e99185e0dd903a8bbb0d8c1b08afc832f0d842ee4003832e000a2ffc1970d31166e0cb91d68aeb065c2ba4571832e15c223fc36106be2a4a15bc59b08fe28bc2ff861713b228ec81c8a6113da0dbc2a587051086410492292c90e1e287c3588633056d1c161a691db14a1185e2ff847f145e166c1ff847f14ba166c51785ff148e11bc30785370a760d4c77389d9147629842a7861713da4bb4975834d04fe024c824863308bd185e5238537093e185c820924519d6287a30bc8430f1a0c4450845ff88fe166c5178a0113b228ec0588a610a9617fc90a8a5c8bff09e431c86170026291c10485fe8db34b3492690ba8dab183c9ab46c1841209c4118467b8e4629da334c6390c2f183c23782790f9a19dc18f831b209911fe2cd8617242a166c334819308fd18de1a692de88ff40e48d980f11dce026c51d8afd15f229f433d81970c2209fc1a688c5085244e42688aed0a6a1a748ed93a3108621244258325041a41043f0877b09261254117850b08fe169c8b786370e1d19ee308827f069a11d42f7867b104e41148ed8aec8cdb18cc95a46698326166c8d980f11dce026c29d8af915c614dc237860f21b21344576869d0dfa21249b2884a8cc72bf457c8ae31526196629b93dc8c8306bc31ecb37069a476c635462f86f21c7c98e461b8b521ce230bc193159112b68c084ad0fed181e9a984928c070d7c5dd4099884e02622ffd03913d917761ae8ab88b3b09ec82f459b8b36296c0c98af68b37066c0d089d88b1f1ae455c458594fa09c4549457f8d3e17fa289c2fd10f100fe0d8803e89ab476c843925a8877411419f43ff8e4a185a1ccc09b045d0e5e263802a872b0de436383b687270de4360871c867b1b1c26442c9878610849a64197867a0b244da833d05920e544a9833d0592266c0cb84e712e613a444684d10726247c081831320690e4e26a809b05920cf44cd8535073226e41c983970f1a0ffc42580f10eaa359429e898926d210ea26ac2c9067a266c29a819709d2223459991ef123e03c41ff43b78aae0eda1ccc2c9067a232c19e82c9032e152c26a888d136a0e644a9857f0bb9135619e82c9032e13a44cd4399867a0b240cb84d107320e5c4cd84d7134e232c0bd854b0c060f4407888551aca491496485170a2a48c449a443b8876183c4d744a78106046c03e8020814f028c0538020892f010489543ff87260e64352920b21fe125a19ec19709c6066c46143218e1a1c3c35886330c3506761048012832f0cf41ff8197034206740cd8860833b150c0cd853107260e5c4618513115642fc59988bd01360c820cbc19d067a0ffc0cb89a911aa135407885430de605ec25389a289ab150c3798399072e25746b288d50a3214ac29e817b06de265430388550ffa1c3c2ae863308ca4d3c4bc419d833a0ffe19e82c9136a0b24465817b0a960b242c7899a867b) (ReplayFast.packedGroup 6 0x105c20d80410bf20eaa092c1250bbd20ae5ff86b91799209e3c68af29047019c02e82028ce34fa402a466ba28219c4806866b202919c63338671201d207e298852f1499206689885230211149e293934f005502661098098902f17dca0043c789ee0f1a3f9c3fb07de39323ecd39d03711f5e0e183c92431168623b85a08d871b1c175433d8aaa0cf235fc64f0aa6132435f86c3042a06c42fb8682871313dc1c444e595aa13944e942a38842116441c82a28bb71bdc10885da8f831f0497c47c386b206223e0c53d0156224a2d3c5d10b4e009a25ac4b50f810e261e18388896b12d43e147d5824e049401047c585f62ac23e1c30105fa28223e0c4b514320bfc5e447a9a2c62f9434e8bdc8f0b145c87a456d8d3a124a1e7c8b70ada208c7e541bd842206f20f0c3cf03c217a2221c481088506f61ac81bc8d27028408e41c5842241dc3c281c50d251e1618a81bb00fa2d2208ec12102390ade05082b68ee3194c9f5469381420082052c3590a2e120c81b8189014a0422320c2110475146e2718ac6823304647c8903906b215640d0819b13aa146c89f89df0c4b11ac4eb451b8342066c4eb81a10336277c81c89d508da1dc431289cc88d7138c235411986b204648cf819b0346146c1ac9039159a2b1c56284e308d62b3a2bec46521ad146e1ac81190d2640e40cd851b093e28fc43182f10d56465c3208ae915e62afc584846d0af919060cd90390f0a1904575478583361e1455282c1156d1e162a1819b2072138c34e8845153a2ad423686188a37066c0d1835902321a4c568851b159d1a4e2aa84c90d7e1b0c0d885e50429146e0d1819b158e138c81c8ac508da14b42ac85430c32157454f87fb20c2410428d925b03aa115a08ec11d004111ae235852f0d3a183c8748849109621343f087550ee61574286850b08722acc8fe43218d46496c35c82f7239905d608e80fb02e9046608c90390342066c1908693139627544eb89df0ab206840cd846d0ee244fc3a7920513c11dc6498912513c215f44e74693a6aa040c18990f3166619ee05093ad00410c860cd81a102320c844ef9039033606844ea89cd13ae1896297878d109a1dcc425875508da066c0d0855909c649ec286850b0a86037c4f0936901e244fc8f7809b0da9112627b8624864304643b090390232465c0cd832115d22c2457984e308da150c2ae87fb2082496ca1a8abe864304640cd903906422bac55182c125062ad2190c6ab2072465c0cd846d0c82150c1908a9108922a1a320c46d03362abc57a84e30d461e3430c88490a161f8424783a5079a18f627b9006864304640cd8321154a0b049418ab68643150c236819b02320c8493d87fb2506410492d8a9c8c4b00840428ca88a3b0c3c7e44389812e04849794119833640e40d18ac508da0d647c88ac70f3615643128ad1071241848798b330a2e028401081210796147408c872f09ee2b0c99c8e4882333e4483085170242155408183cb099e046419a83151f110e260d1819b159e066c0d18a9f1f221894568855520722b142368359158e2a2c2ac834b24161a94424873d0c7a2b3413c87cd0c664cd422b872f0712138c17b94088c7b068c0cd8ac7241621343b9846d09c649ec28580df01e218ae0c48693030918960cd903903462b14297846d158e2a2c1b68625153e2b3c190c36d08da0c82312c5530a861e6c83090f31666145c050802102420f2c26787850a390c862a1920b0c32210c26884e120820c841e643398a16037a17ac2f5067116761d887f280370d6400d45858022001408445718bde2832126c7770499144e2b88770856f0294010421f813e184c1184197856e065c10f85850a262d8413892811771144e2c2821f032e0adc1a8919f177209e466e83170a26200c66c45858c82087e15b81970b0a1ea410f9281192a189210fc62b0b3a030c10f867b061e156c63d8ac90c7a210c3ab904108464f2c964421f843e19ee13d819914f9087e5f9859d0c56156c59b8c7b17be30741a6869f05ee2b240bd854b248a290c42a8789043d198e63d86b9183918ae331862a8b3b167433d47ab99be1ae462147a98b0a065c15b8bf303561f0c355807d0c2f03548854585856e065c3d58617250216145ae8271176916160cd85848c4b18945db827f161d189613c827116bd185e15b87ab032e1ea457b8b9b176a4a0c6208ccb2072189413c8cd712620c5c66d91ed0d3a491419b8855208a1bf490586090c2e302a3d4c2b70f56065c1a8819b01b6467c9418ab9207218943d489311c1e50842c48afc8f532a4c13c8af88ec7084437b837b0ae719441a0908b0ae60b7616e8695275119ee5878275166d198e13d827f18ed18ae59b828116bd065e3158197242a198a0cbc19719ba18ac33d8b61056e198c943835319c22bec5a1919f17711cb610486390162004a33dc62b0cc6485415b866306a2467c0cb8cdd056e18ac331928719c22ee431c9039197611bc57d853b0b7232742f784cc8cc7065c320cc7903322bea315c19719b2144e0cd8afa84a718e41048253108511fe27c9254832f065c3e0872d032e11fc33d82b7236603ec77385390a9e485421085b9256a00ac839921e88ff1cb40cb8a3b0e5a0adc0cb8bf30d5646cc0808ee701362fcc3e186250a76485433185b9076211fc2898cb9199a326c301c4690bbb)) (q (ReplayFast.packedGroup 6 0x97443689dd03aa29a212ed1250d9e2012124ca6b14da296429b860f0d3a4d4c83841d58a6e0dbca16821b10aa27ac3ef824880df11f42b6402f800600bc037828504ba0acc51b853b0b3e28d40158a2b145211a41ac818901e242cc04d89d106de152c29b854d21b2134451684ad0d3a0e947ee84950d561f743f190410eaa46ac3878435143218cc20e81d525690a1612e89e7145614ec2cf8a29013e28d49d98a2c84bb28ac1598a3704ba0a140cb442788fa179a142ca350a6e274429d835906de06240788769145909760cb82b3146e28ac4f38a3513a20dbc10dc25d192101be0178003050a14ec86c91f700de134410d80f70a6e14ec34e92b9031a212442581970fc21d542cf83cd074a123c24a851101e21fdc04d8469086906361b1818c81ef06644eb402f800600bc07b43fd89e61052017c02f0b190c8e839825a805f00bc515853b06b2062407890b3013621d451a85370c1e0c8c1e68a2d074f14dc34e93230ed61bf2191c32321b2065c2688a2d08fa1a74303402f850a21d40cc853b005e202a1c9cc9110a2229a017c2810a760d640c480f1005e0f342f7940f13bd00be191819713be275c29b802e86cb50b435b84dd10ae1cf4369404f8bde0e9427384370f9e1f4c82087370fc24b2493083fd0802125435a86b30c6a013c350923f0bfd0c8e2cf84f30a2e14642e6856a85ab1a7c1918bef0acd0b46237874a81ef000c037887501ee28ac142c19913a903de07b89e704fe027c237834d10da14ec3168ad3107a411c90e884b0a9e17bc3198755079a1b5486c841d09e645a46ee8e8f08b214a439493f1097a0e4c12d40f78a6e217c425873f0eaa1dec42487e105020d1c436853b033227249c3846f013e411c7788439086e49cc2b386e90dca14444e680f7074e124a124c69d20e1086e0cc89e0839b14cc29241b78a661272037ca350332277a001c9db2252000c532806f1262299c5248537036e28849228855208a1e3450981bb062240fc8768b7d283506de1a8925e80df2924894800313de06dc0378a12836f0d3c89291e9084e2882037c34d0de205ec34f92751086213c820871919d628841b39245050e12e4533879f14b608243a08a02805f4ae434e90ff20e1000e524912900de298c0018a0314ca183c29b8a6513b6127c17883510096176c11f865d050a1ac416a86c91442294c0e583670d3a0b4498c86fc80070d4410e888904f2299437885370172299c1ba855724be40fc1c38a2114260bc41b2834b27c61a7c143921d208e210c42492390c6617b438c87310e3a4fb4358802f036e0924168875f0b9e073400140b98a6e183c33480b9240501be5248a6313de086c025827f013e11bc12288890e0e29941a687c715be24fc3e6904706520834424884b0bde17042f6823f0ef61d5432186b1270e1b5440e851100de1a342cd421b93de298c5018a490c2644a410d8a670c72299429b834d089d086e4ed8a0306d605ec4f78a65069a1bc41ba86f706a6082453186130aae2b7c421884b0b9e1dec14290630682026c84d91ef01e2294c4f7834d15be212c39f88490fc214dc50182730c261a747789071147a086c52d444f889e276a454c4d117951496379847d0a49109e70f8a668447117c22e8427078a088a453c4d7279d1d2e3a585032405229614f822e914713cc99643f19fae40041f88e608123024405648a18222043c558489f82221af4837489d860e4d6244dc3051c51226610b889090df46c443748978d762b02449c111021e1adc560486fa6862a22312c46310f913963098c8288c73e440cd81a113be066c0d0886f08c61d044ee83530c49118e437819b034227842a1811913920d4c27289dd13be066c0d081191392184c13f846d0a86027c29785070bc60d342cb87c7208e13444219049064a0fbc82086330e1a274c35883c322da118c28b92ea89cb277c236809f0a5e18542838ad31096194c3aa843909ca10749a7489186ee4452446d0bd021100fe012803e8e8315543a0488b860a4f02443d1990f1922163558f9290df21bc43e4881869a135243ec19b0342275243dc559227d21be437887783424542437c1a1023221bc438487383362782438c19b13bd21be0cd8c271391177e30a8ce684370f0c10d85de87670db437983b284370254819821a89d73ce415844e589d61392436c60f0c2627ca435c60f0c262a0a41dc60f0c262cc2276c4ed09d627ea10fc27f043d1b5629b86d483a31ac40e846718ce220ea38dc3130e3514161aa925c80370c5400d425784e6095a014c5d3005113661b8850482b713640ad45b98a7616e22d1c211232909ae1bb826a8b23168c2c8423b893e08441b98351047521a61ec91d28acf0d142b34867926e4b82037c5a300dd21961af836306c22a6a430c35f06c22a5a42fc60f281916262a1858890832dac3078b6c907b28ac4fc8c27146920ee41d8b9304fe2c2a41dc27904e22cea340d41d172d19c6140827504f62c4a01fc211007d078e04485fb03c519062c086812705009e2e8802683d34b0c10881e903b6190495e82b727d206c21e3c11d078d189e2e983c083c70c5c10140a98422189c05481dd0ce206e201fc1e3007e0d02267c5550e26133a01fc29103ca00fa120c6a315e508ee120823a828716a40a1482f8aaa4cd2416c57b2111177e1e188408757) (ReplayFast.packedGroup 6 0x3142ca42a9803a1a8485f8b33275e4fc40818357003a066c3b485430a36165443f82a904d70c5413580892779146e0d1851a8b2b068c5678a750b2a2b1a3b4c1a315a11cce0d089ce803b007414b873289ab1354542461d869a18723a7c74b184e181c573474b950229ec2358a788e8742849b94595869a16542ae47418d424c9239dc8372849007614b855907e6075c24d810323de42fc8308313262e4a0c099871b02e2007427d4735822a0eaa399c3f30c691c761ab83150e3a00947ae471d862a0d5c144811b113222ec9958020855321fc1e184f705511c4604481708ddb21045a9426b85123e2413546d58e563f0235ac653269d1ace92d8af48d43156439992c082672ccc85f93f1275e04ca34bc36f06ce289a346c541032d19d64e8828113b919ae2a984210fb119a61f08ffa8c470704311407183b60204038463583ae16340d086351f22066c24d82af0a8227844ef89d70b420db4648847d10ba1a7442a885b01e21f7c82287731aca123c874927b0a7a10b44ea466393a2275c0c689de8c6b3e441ba903f1f21118637b855708c1179e57885e314f5118e2c38f3683af065c2f3858d03ae18d40cd81190852118c942852f0b1a198c33485b508da16248928a728cd31634613842908c64a1408c86630a5e43c42368589224a2afa331cb09184e2a12321c46d0b1118d60cd81190852118c2978b330136190c31a8b05161221ac90146438852470423144d594e6135453d4635984e2a043a78a8483af066c0eb45ff8842154c90c92b5079217b60638734871709c48b041d78bce16340eb838a89d71cec2f141d782320c4c1a790bf14f209c4104810316662ba40eb8ae10136476c303884b15ce1dec942822b15d606cc26a8f5d1569121e2718af08717179c2c686350c4a0d3c2c681190bfe427429e853101460624842824b071617b42a1836d0aa610841e592b50d5e18cc05782c710b2216c3c087730aba18a406d916087170d3c37b83750e42155424384eb071515b61a7856c8c6b0464312834f0ab214f40c5809b0bfe44fc303862983422722303c20904e61e642f145ff8342277a2f6c1a113c1179e0cb85cf8336068c2cd8ac50b1a2b3c2e6c11925b9170604780208b6b138c53d45a18a6214b4579459ba17e3e422cbc58122e116362ba819b150d11c627084708aeb21dc2ba858d0b0511c629885e308e2484a2c6c34f217e066c5478a9108da11ac2719437152e2a4c2c681190a0e29ba2c6c54326d22a6a2c1c1a303362a2a2bac19b153115b6188936c8ad7476c5ee42958d2e0a52292c7bf0ae9147e13c82711641139e35b8662899b0bec9b044cba072279a25ec0f110b912a630885a088b30be4227c6bb0a3d10e623b846d14950eae35e91b123424882154c08907550a9e15382a9036603c410288a902f110de34f86ed106620d43f290450951088614383490f4a08843c493ec886b12e43c593f884431bc43d187a50b9e4114110422d86961bc4822822c884b21e45aa4337870a0cda1c8c32f1da10e161c287f307e10e161f483f507ee39421adce61251e0f8c72b4337a84e397a18ed3f51f910ac615891a10e210b6619b833b061e0b92169c47d0fd24dca158c547113d0ab62738c58820b13dc082429985a61c32142c31d0e8509f69b983911e6509de35b91cd268509760b884bb02f1092643c8cae84470d8ca0a4105862a40d207ed37318d9039613e8778809f0bf413b402f81fa04140104003800600bc90a804e817309e4009404f809e14ec072859f079a14ec2cf8a3b149e27541a991b31dce292c23a803d005617bc11b89fd06e602e41f9810881734fc410890bc80d70bdc51c404f844614ec072849b0b3e0f348d98ee7007a026c1a9853b0056013c078803d01360d4c12e80a100d6295412480b880d714dc1d283a709ce1a74307849513ba1f743f0904110924b24922878d0d62288c50a84cb0b0601ac125425d84ba29544f585ef04fe0d34823425d88d20e941d385970c1e27c2027c46901e229a452b89df112a013c2f7886d046e2814124c373093e084415642378c7209e42664223947629645358ee7013614ec072859f079a29b430783a6839b151c35b926b2142476a072d21501ca29340cb8a45039a46cc07889d503ab0dbc42e41cd81ca28ec52741178d3e0d2c30240b9817227fa072c53b22d246cc0788a3b032e092407289dd14aa29a41b785330ed1039677391b31476075401e835301ca24dc08b8373093e0844433888c822f065c51d91b301e2092435b8117224a1b3c0968f950c1e277c5128a05022a09e477741178a9e24dc29d91b31dce00f408480e70a52107440c8585032e28ec078824908de0d4c35b8117070e07340fd8ceb1d761b3c0618f86839b153c2b282d909fe1f2404b84070cd5045e35b854706b60dc43678f950c1e277c52b817b0399039677391b31476075411b819701e2092401e83530d6e088c1b9849f01ca042415b822911160ac49b187bb1a0a03546cf40e581ca4fa485e91c5022e18a42bb86cb1b3e37e433a8de2844728ec8d9853b1dce075411b80a10b6a097412592a30a9e14ec2b292b509fe109411183c50c5201742d4841884bb28ec2da854f1dce46cc01e83530a76042440c80e701ca507c2948341084a0dc41c282990c5107560cb80f1049200f431693f10212))) (q (q (ReplayFast.packedGroup 6 0x65a054c39d26d20dd437b80a9003e21ec43883530a7a42743ca85310312026c0cd84770c521a7c13f93a30c3a081c31990bd04dd02a61a88375087a1974364839b01510e760d084eb0232065c2a084ed052a4da443890390a620cf40cd839d139913b63b084eb803e4da48a8801f10e2066c4e489dd0c0e309c04d909d10f9091e121824689cf0c3c0ec92c705ce316c091885289c715042a18a6089c30c3499e44d5823a325c01044998d6e1aec6124487874a0f32017c2951399005e00b802e88931cf4997402f862a00bc28244398a6a1262219c4d70d4d100e38384e680df14d403743c78a6a491a1c4cb150d01090e201824286870d0c1e3438582061c7219ec43900050ce62a38c52864313441c2404f8686013a16ec4ed267d0b2640f8002855316345ba4295852e18d2076c0ed05290a9e2a9838883d30d640f442a38aae0a8a121c33b05b902162a0839c80e302148298020803f007c121801d163a01c42838b5926d24a0c5ad82c11655090e0cd807104864da400f8071003a29c4541834b25061352121c01f003a29c40388a8106a611dc2da8a830b2a0aa200fc19b003a007c0388353054e2a942d08827108641049418ab723d21aca00fc07106a60a9c00e819b154a16845788af3069211dc13f801f0c22412427582430c6617bc6138ad505922b82153c071003a0ce421986ab06420cf422486a52416212442687310e7a1dcc0cd807109ee138c153854324f6036c7c542a7a0521c84941834915820c5c04482a6889313dc0cd90f10d4640a4390852e867b066c27b84490d561a7427190290e424a0c28d4321886601c400e81970a82134c243833d02a218640cd80f108da359429e936925060c8219ec34d0336134c2a0852d067a1a74424884d0fc21dcc838855d01e211b46b2853d1545121e224819b09a64da4297444983362ab2219c19b00e20d4c19c852d003a1aac224834d0d3a178c426877309c214342438545032e13dc18b8089233e05d47378a97086603243a745458a82054430c80f108da359429e8ae68a1b112400e869d0a5a0ce43558477003e13dc2719006803f065c7078541003d13862968aab08ee09fc235861d24f62a8c319854105922a9a224c01d0d5601c41a98339160a2ab487884770d46467c54c8209089218f40cb4449869211dc29685410a8a157407887fd1aca1ddc29e821f15d110ce0c3909d0146112219cc3cd03360074355847300e215f42cd86a306721c8481043398d460ce40788d6523de14f404d84330a1a150c5848f4715d510ce270852d0aba18643fe843315d10ce627083390a5f4a0c297459b955a0d348ed884d0ee6435c2a19369155d15f600e86ab08e601c42be86a30506166a19cc3390c31151629685410a89166e2ac87272041165630c853d0a1616540c4457d88e62ab4555827f0bde13aa2a2c59b0f390a9e17b8287054d14fe3598ab686432bac5708321156914be5848af306422afa28dcaad154a2abc4408a9c8a0f01c414185590e8a01c2254cae915d60b0455a428386ea0a0a225cbcd15462fd45fb873517fd090e8cf8a9080e3068c038824288670e949c84071834601c427184e480e3068c263807108ca10cc1e68615003a156435584e50f5212a4225819b0a3511960cd8ac488672b4c4258755109a1dcc30a843308ca141c2a28ac6886b1a8c17b84348a372a7c2e68a8b0d4a027c2368f47083a1ad2272c19b158d12a6254819709a611b428344c783362b3a254c5410a8a2b22242c61509c911c61ca872a889718b4397902c8867119429783a50afa143421943c786ba50c21d5c61119910cf68ed8aac86674e74053407180e2068c121c19b14e901c60cd81a3158e068c00e8071159e2a7c0c384210d4a482c42687730666028c28d86ab067a02242fd83ab032e0f1c16483c30902192c32382428757022490588490e7a1a9429885590a820e742ba80d708ae39ec96d93250e550cf62108559079a11cc93d900713d213ec992833d26410cce29884210a7a211c22580f10746146c24c4071833601c2137c26f014d01c60d1853d003a2a7c5668acf00e22a2c25486070ed2026c230884708f62b1c078851b01bd01c60d18acd159e11dc13f85310c3a18cc1d584210a6214f403880fb03120ccc238851b003d11c629f939d0d1901c6563842108ee09fc298861d0c66061c29e80a7037201c413683cd0d1a11c21d5c1870a7a211c0c5848501f60cb4198802104df06e41374071958e131c1e28ac90e7201c43b4810b023e0eac55844998d4a482c87f84988bc700742f187010bce1a9455542d985b21a54365864d04cd1a867da82251ec5088e1a182228b9f11b41ce438b8716482c421904123624d0c5bf438b97560e2c61c459b8fbe30622cac0f101bd15d6351857485e70c3c5f5422385e6088a00fc477003d15d617b93f887171a8c17b827682a3134c0a841d789a6186200ec01d0a5a075c166c1a10336275a0ebc2cd003b00740eb8f9085531d2c541426b8d6e225a0ebc1d720c22ccc28c826b003a1d02135c01d20c2146428a8b3303ae066c28d87690a86165423983cd055209ac2ba92b506da18cc38788590f02068c062838b14e909ae85f8b33275e4fc4081835704d50aa614b86b50b9d075e00e819b052e156415481d70ce2166c24d854116664c5c707872f1d5a) (ReplayFast.packedGroup 6 0x12c05880ec823f11f426b80de81db1cbc0a98375215e0d4c14b849b2506047c29e909d08c2359407680fb0682118c12d411f803a0a5c00f872f0d560d4c34f9301014618b442188491d8e1d5c3f092eb262e3ccc29591ef187603c483840a3803a1e349058537195d007e00f811f0146007c0d4827507ce06641598b088353007473b801e8147028c00f811f83322a62051c01f005e028c58282fd009e1e9c39e8af30d46135c37785ef0b722b72051c199003d00be00e8e76803f007400f802f014648545df40a3803e00bc90a801d160202c400e8ccf04fa4a0c624402f803e00bc0db853d213a061c6b280a301f600840d481c717862ec454c86a3086a0d945c38ba3023e13e491341c7805e0db400f81b70a7a3594078909d013640e42a381d7160a2bcc0e38a8283af02c40bd802f06da007c0db81a9030e14f46b280fb213a028c0108049013640e4379942d10aa215c42c885b0f221e043ae84b90846042c06e839f16d20dc4186827106fe0caa0e3c27924a2135c351849d0692215413b8509049a136a0dbc01f005e06a48d980f1036e2ec454c8bf1175506de017801f035246cc078836d038e2ba40db8af2838f00bc00f81a9236603c41a980b103ae388c0e38cd127ce30fa0ebc0b1005e007c0d491b301f63b9c04d853b06a6075c97692eb0126083c6688b591966184c168420f852e1aac24d86b709ae1a8c7648d2f1d8a29043fc41d7a36603c4773809b035601240e380dd19a1071e1b684d70d4649642998ceb071506a600e801f005e338c5808bbf0c7202c456b8ceb1891007e0178547003e061c81c8151167a2e541048271159e02c40d0c0130c6610842dc854f0fa1044e81c870708ce00743388acb17222ce43968c7c803f0a5c00e8c7f18d231c42dc8c5d095a11a400f40dd8b7201de058863915ae02c41b7854724fa18e413c885910b602e41e6874d0f021cfc3ae81a9041e11d406e82550cf2064403b917b0226144a0a8c01d18fd00be00e802f0a7a06841a9909d1aca03ec05381a319ca2c245e38cd5016205443928e2304fa31420a8c01d16122f1c0588cd519ca126c13e8c51023e489c27c802b02a1068e84e853d1aca03ec053849b02320c340ef8f7b04b611820d0c01d005e0a5c63f8c872122154481c8c830ce211fc62e819b88ea1ea43e541518842153c29483232569046600e8a3b16022efc66780a998920216058827c80ff00740af402f803a00bc03f9369242a339203fc01d18fe0acc643402f852e00bc03f80a9010a3352054c01d052e18b40428ce516122db45e38cc919ce3b9c30980b10b724c5c8c083cd074a3aca042c01d0c5a28ec9808cc116022efc5b286ab27ea02c404f8e93262e3b1a03fc02f0ce20a5c3168c69167a12143d48884805f00740178c7119aa28ec667402f805e33ac03f8a3b161210d4628407f803a312421a8b00805f00741ac829718fe320c6348e2d0b7211bc62e9181003f1ea435585dc803b068c00f8477005e01fc0d0808520720074054811903360b046758732810b0544137819703ae02142ac80a9224a13f4157912f0d9e37bc00e8353223a0dcc10893550476071c97488670142089c05a82ba82a30d4c04285590e4e46e2017c07f08ee007c0d0823d0a7a35941a98795052a108401782c7032d00be11e853d1aca03c4017815105990b1e2a9810910320e5c9ce423d83ae00be0cd802e83af21f4042826f09c6065c29885ce82330214439407f9f22007e00f903903ae0d4408c8477010a01fc88e8a3f10c60bc40cd823d08da12a4225423d803e04647079039032e150429880850aba1fec3fe87ff2082411439e839d241650dc415926c80ff007c81c81d708ee04640cb8085033608f406d80d101ae0314239846d079a2bac94186b70d9e3a1c7208eab00fe452a11ec19b003e40e408c81970a8214c4042823d15d62b84269855d0ff64a0c163423d8336007c08c8531010a08f457a8e0f2506162455b42c7a08221ba11ec01f023250dc0cb41d788ee007c08c81970a8214c4042903903ae139423284d3033611b411e41d7803e04640cb903908d6066c2a08531158a13942c1846d09a60db40eb855d153e1fec59990612082145428c866d058d10ae21586fc847b075c2ae823d0ff64104a11447788ee0684438801f207204642639283232e066c5748f710c862afa275c58b106620d4820878924e21c3223bc19b010a2c22235c19b010a2b4221ec42122910e6e329839a873b021429f423d84220d644318a9f03cb040c1848f5d004a224201fc65304220ddc34c908b03ca00fc0d8823c8737154c86480b5243214f42108527273a0f2429480a7090217b21aac633048710842a98527281617fa042c6f7010a090c00e835507360dec10881190ae50e6e121829520d20212123c3590ec5021612180850346007481c83550736131c272846b08c9090e12180850346066c54f41b9837208fc32e824683af15040eb439b83362b3219ec28104f62d5a164c28104f627c2137c6250232007a121c085048609bc14b834b034640e408c81970a8214c498987a90e0221343b9855d08da1192137c1a3010a131a121c01f1f220216042839d02320d4411f865d0d92090c2ed4085810a068400f801d0153066c4e6408583420e749b480a9010a2e6c00f40858c4a21c4164833d010a)) (q (ReplayFast.packedGroup 6 0x424423f81d784ea15440cc8a7115562a8430885ef08ea3e0430d8f7e83ab06645518c2714e106de29d8bf306b206860c480f103322a9426b80a92571066e0af802f0aa22fcc00981a117b6424481c847f0a3e2f8c0cd8bd883432fcc0d08c27162d068629b8bf30a760d640c487a917ba03c48fb907117c61f8430788490df9057e0178bf3002604ce5f281991559046626b80a9a1fe01ba017c01d002600bc1548a95003a2efc5d6869d09ae1bc4830852b217e2ea4599809b02f615240cc8b9125062e0c13e82d326e603143f39391208a10aa017c013005e02a40af83130206126c0d0813302321c6a0d0d03d066a006a0afc01d02be300a054c0a9041e06a40d040a9803a075c0548b00805f4a0c00e8013046a06dc1ab8103051212840ea801d0d36004c0db802f26d614d411c9337108641040cc8c91160508e6009801b034508d6941822a845b0074609422b803a3a7a017c01d002600bc0eb820f06ea300c85f8caf184e42bc5aa420f803a07520ebc01d199d07560e0819915dd070600e8c6c836f00740a4c11317c1024600e8c02805f004c24d81490122057c081802f035204cc0d0871b0626046638884fa805f024401781190341057e00e8bd1010a2aa2048c1490dee004c0af81b703460d4c2708721038242fc14484d9166608e404841c1803a2c7c9fa8c110412309c9d1938917f106de089835702060a2479583091ee6161c79b8b328347007459c8be104e2082434e931a82bf007437b8013036e0d4c0d1830d1826040c26c815f1eb906de0a8811306ae040c79583091eba42fc0afcb33038202420a4c0130292057c0d48761034106a600e819915764c14227415f803a0de40d4815f215e2f820d4c289003505260a492830231052600e81491cee068600e8acb010a307a0a4c0130291057e1ac811302062ccc3058309046a3d720a4c37906b20544089810305120c247c483b6822700749be40ed84f60f9a038d43f0c22183c5a6404f85ee143a024c01d186a309c596401f8e521aac3d4903080270124009804f003e2194038827515362a4406ec547086501c617e83e710f22bd2027c07105660124038853b0026007c2dc82fd0d3e03745788a9115aa013c26e857081bb0bf434f80dd2572135c1af88611092112454640dd85fa0df408f887901e21f0c3384071803a004c00f930900922a5413a82fd10f22bba024c199002701240389215002501260388013003e0374545869f00921a3c53a820925ae2b148488ad106da324442a904524162b1a024c01f01ba012403840dd803e004c03880dd0a920a5c3d480ed171a2cd4058827104124b5c6309091030e068463940ed852e007c3d4801300e203741a58535056603b4302838881db007c00980710a6a0acc0768117172d03b614b87a90d5602c40eb40dd80e2004c00f903901ba318429b8117056631ca06ec01f035201c60098071003a0a5c35593f506a6126c94180ed23d21b3c05c80dc81db126c9b486cf01723e7206ec0c3019e03547648e95029239e205cc01d26b901c600e8acb003e0d2c34f8071190201de302853518d901c600e801f159601c4636801d0d3e2e4459c827104124b5c632853d06d602c42a4817b0a6a135c13e8c1f06f201dc3ac877f0322094408581cb02be14f40c4832f07220b9435882f10e7501de26b853508fa082434f834b0de21ddc3ef822d06560f44838848f0c120a6c20e83a3053a08aa038c01d003e004c636835902be18aa009c01f01da004c0388a8b2366057c5484071802603b400f8071236628ec07881b70226007c8d980f11476037403b836f01722c346489087067d02e623e80b88227044c00f41b7978a07545d74113a07201de8d980f114760d2c06e807704762e9206ec11f176501c600980ed003e2e4c038867116160cfc421871909722dec1878b8d067e212c3bd86110d3e0a5c08f86ab01e23d943fb829f073101c60d48b8c802703b400f801300e246cc51d80f1022603748d980f11476007c0db854724a2047c42a843b14f506de08f8af481bb46cc0788a3b003e0374089cb0715e20db442e40dda072007c8d980f1069603742a3836d1956217457040dda36603c41a5811f041d01c600980ed003e0d2c566804914ea01c45688547022632ac5624071841209e42a8869f25ae4e8c562809b030e11fc36c40498a760d640c4815f158d004e07681b714763b9c1b580b10a92007c038804900ee334c5ab82710412086c0098cb10c66153c97d40b98d12037a024c01f00e246cc07d80f11dce026c51d80b9014e012408f80dd16b6082434f93a2817346cc07880b10a9205ec1a5811f041e18e465580b9169a0ca426d407194760d2c81c807100ee334c658823b8d3e089e29b860480ef057c8d940718356012477380a1207246cc07d810101e2026c05885490696047c107863919562b5c03b8c3309f20c34038420f84f228ec65a90470bde16e464c41b7816203b400f82970f521aac0db867103af3aa40e3cf8501a2035c74281491c7d06de1a59039035231bc6308279208e17bc2dc8c54835314ec1ac818902bf03c408f40ed803a007c14b869f01da2e445de804b175a1aac1ba811f01e2359429e8ba9215e11bc307862d202d03b600e801f02be012c397837501da2bbc08f80f11aca14f457290af184e29fa076c01d02be) (ReplayFast.packedGroup 6 0xe4a03bcbdb17ce2a7c5ec8bdd074a14cc1b7839280a316e4017401f803e4a04009401f811a126c009802f003e156c02886cf01ca01dc34f80ed07ce1adc35580db203d03b600f8051002600bc2ad808d01ca03b403b411784f6057a076cac108b22bd203bc02f00ee004c2ad8b0881cb0664046c02f003e014404681af0026156c072942d022e215c29a87910972306a072cc25086a31ca046c02f003e014456780130ab6308c64382f704b10146028801f011a1a7c17e8013005e1aac0cc80e50a8e0d8c07640e58d3e0bf42ad853b01ca2bd2076c6b715b61374076408d802600bc2ad8199161201de2a3843315e50146009802f003e156c29d807700a22b4435b869f0696060c5638a75023e135c29a81cd01e21cec085818905e20cbc963405180ee004c017801f011a1a7ca168855208a437c30488570e7a1adc29d90d909a21bac2f5805081db4b6c1e6408d803e00bc03b801306ee156c29d8c73023e03c40c4833103b2478203bc013005e007c2ad8acf190e1524a16836f10ae427c64386b706ee126c63887a909ae0ce456d810b05e2076417982d9258d007e00f8077011a0664076811b0502052208dc22302362bd2076c39f03422b0200fc08d00ee126424d86cf003d0236017807701da066c00982fd0d3e06640db808d03aa0cf41cf81b916ad075634f82fd05022adc53d81b986ba057a0dbc53b08b2047c95c839f01e2212c3fb81890ef6026c1ac927314e5066e017807701da1ea40cd81af958e0d2c8ed88490e7a15d4558419b8026066c6378c1b011a12e459a843b0f1d066e1a58013023e135c29a91db086a03c4425839f0fee1dec046809b164a09fc308822f053e4ca439d40ed81da06645798b0505022afc08dc57521060d0a076cc2318e210d45674077823601dc07686ab0e520bf434f851c823700bc03b80ed0d561ca43d4834b0a76004c0c1811b15a22b345638a750d6e047c26b853523b609fc308873b01e2212c76f87f70ef60e6208dc11b18de321429a81168237046c1b285b70799046e29d8183167e31cc308811f205a03c4316811b061e1fdc0c480a7065e22ea0c1c34b06b240e40c480f1023e2b1c639822718c1052657880dd160d03b60cd818300ee00bc0a48a8301da2c220d0c28107cd066e0cc818399062b3c6388077005e1a8c26b8729190e1aac81483650f41052600981ab016a168a03bc14900ee00bc35580130a760bf434f808d030606640728af083070bf414081830c220b5419f418380261a7c17e853b033229ec072c11f09ae03c444180e4829301dc017801302922b341a585510dee14ec24d8c6f03221074294811b03b20c3c7bd825a8293004c85680770d3e0d2c017853b00261aac0a48ac7023e135c8ed80f110961fdc0c4877b01360cbc1ac8a7504fe184445280e4829301dc34f834b005e004c355808d03060cfc421884b0eae1dec30885490aa21bdc009853b0936046c0ec830f1ef6096c294841d0322066c197833102920c9410f852118c1066e29d8e2d0312024c08080ad094e11044b341918a9205ec3788535084d060e34f853b166a047c0788191031101de0c1819b00ee0664582419b8306004c17e86ab065e068457986a309ae03961bb81d9061e0b947de81651c8e035c7db4077805e060c24d801300ee066c29d8e2d0312026c07881a115e60394435852115d106860cc8182833706645414183805e320c56787a918e2060c0c8c32f09ae1524009837703b20c3c17282e702161ac493587e5106616e436983cc830700bc009808d0aa21bdc29d849b1c5a062408080fb03b20c3c7bd825b0306024c29080ac82930ddc0ec830f1ef60b94173810b0f6241e40c840fd805e004c046c49b00ef0d640d5879b0bb600440dc402f80264a0400e814900264a0400e802f04560d2c009808500ee4f3404681af25e203f413d83830f4641040cd869f02bf0d2c1c1815f125d066e00e92652642312a046c22b0d3e0074115802f00ee4f34046801d06964bc407e827b026624bc1c18c3502bf1424110408d80ee0214009849b048e1cac36780b90d5640c203bc22b0d3e004c0428077035e00bc07e827b011901de017822b00ee03f413d82fd02660074017822b15ca0d84124413384f6185404f856715a502361bb81d9061e02343958f9f18b6139c34885f70d5103f600e82de80ef004c1bb808506b2084434c93eb03b20c3c40b81ac805f0074115834b0d3e00bc6408077159500be017808500260236328837b03b20c3c0468f7b04ce1b1410b87b504150216397807e805f007460f8acb09721e4c3f580fc8027004c0178bf3010a04cc8d98a3b150e2dcc0788b7906de21745bb4133802600bc5f9808516de06645434085805e004c0998085236603c451d8bf32506057c1b68c9110ba216c5528bcf0eba02c47994085802600bc099928317e62ab45ea8085180d057e5578c09010a2f5a099c02f17e6004c0cd813302be06841a3827503322abc2d88a9c8343057c099802f0026083a099c19b005e14ec5f980130aa204cc11a81b703aa424423f81d7065a068211acbf3153e2f24058827d17b9066e0178bf30026066c0af820f03322abc0c6c18d1549083e29d8bf3153e2f9c1b58c9110aa41141078b1727162f72107c359031212f45ee419b805e2fcc009855106f2057c0cd81b703aa)))) (q (q (q (ReplayFast.packedGroup 6 0x7642d1835901da4f4c089814904024b2c9a583bf092105261bb835904221a649f581bf03ed044e1ac837704221a649f581130bca07da097c21127fa41ea090cacf003a31fc0c98a35023714ec830805e822f13cc59341138b523cba07ac6f90df60152077c6410e4d02ce06b8f8680fb02cc03e401b811a004c18a801b0206065c1458b330f3619ea076c08d00360a2c0e240e988a212c204bc53b25a5020e0418aa50d3a2ab2041c69f048101f671f80bd1d51017e0098197191a007e0468013032e007c02f807d03f6007435593f502364f347cf812301da033c25393c9011e3a5a03ec01d003e017c00981970e5e1cac33f882f279a07ec35593f500ed017e074801f011a004c0cb872f0e5619fc00e882f279a1aac9fa80770bee07c409780ed00be38fa03bcfb701b63d9202fc0d71f09007e00e805f003e05bc04b82f1011a1aac9fa807d00ee40ac814817f01062d145f68ca31926329413d836310f1020e1fa902080ef01f40468013032e155403f8c2d00ed01f602f801f02d205bc0b1809705e2023400981970e5e1cac238808300fa07bc07780ed0ca20dec133833b042e1352077c01d27ea1aac7c58ed51f1e3bb47a1817f01ea4bc4089819902c2057c580401f803a007c04b805f011a1aac9fa82f1061e39ec815811707f2408200fc01d012e017c178808d0d564fd418781170292023402f82f10026065c395872f02da059c00f853d030e211c0c4832f065a0cc4617938f0ca208a200fc01d09a24fd439585550e5e007c26486b101de066453f8b0102662b92077c01d167231b463f85350e75007e00f8100812f0224074808900be0bc400981970e5613dc04b872f01de155409084c90986106a090c013032e1cac397864f054d040600e8b3918fe31946138b9081df0074009819709ee05cc07880ef022606645808aef078e2aea077c01d17c231b463f83c7183d025e187805f803a03bc02f808d0026065c35593f5023640ac9e680970246040409086e92051048625b8fff07be4082080c01d02364f34179807781da01da077c08900be03a600e93f50d564fdc73d405f803a004c0cb872b01d2022404686ab27ea017c1ca93cd022e3f0c7de83f51f6d017e00981970e5615540748089011a05ac0b2805f00760ec429e8847087e01f4077405f803a05949fa86ab0e561cbc080805f279a0fac08b405f9e0a20bc36182910cfa19142de805e820300749fa86ab0aaa07ac36193cd022e3f0c7d48f6507b203b47d784b7099103a600e80e90026065c04686ab27ea11c49e681171c8e3f0c1fc8fb681d3007400981970e56451427b817702ea05e40908123020200849e686ab27ea391c7e180c91f7e3a3438a80e9030105fe00e82ad18d904be2aa837b0992099c10c812e829305240bf8e7307ea399a0bfc3fb07ee40420b0c01d163e10945b241499cde408c1fc9006822f007462c8b4517da328c61592f1022d04c600e8b3918da316463f93b318c903be07780a6823f0cdc190811f07e20fb47f1411f87f24e4a08dc01d0d560c7207dce311ec6033474140ed803a4bba04bc01d18b20bf45f6408d811a0d648cf808d0026065c04b84f5245206aa054cea9018a3e1204cc0db01863afa04bc01d012e02a404687050026065c8578ceb062e48a419a8375046605d426a82b701324fd488681c6812f004c0cb80a9096e12cc0468705215e0c5c8d3833501da135405090cd0b4a025a076c01d01520234857837519d608cc8d387052072004c0cb84f7076212dc03e872727ea03b430b81c681db4b9405c40b381aa030c70b40a9811a02cc35580ed0026065c05480fb215e0c5c8d383350e4e110c91482b72136433428b851503620f2426240ed81da023405986ab0026065c3a285530e0a42bc18b833509aa110c05091ef213643340b085171d1206c207ec12102d6018c0c48517100103b60098197011a02cc3558745215e0c5c03e8563066a110c10a81c30be6078205cc3cd079e036c1d040b38ec20232054c79b06b206240c286930f090236046853b0147004c5f48196811b0074051872b011a08440098197016602143b88653279a4fd43558fc9037a178426a833503d2099a051c08d0026065c35f92c0811b023481c801f8332007a046c01d17c231fc81c80a3108641046368c65010a1aac9fa879b0026065c565808d0e5632049308633054e167462c408d803a31b4632864f054e31641d88602803f0074984801e80ef00747c6401f95522a54580865515c9004e00f8017147e004a00bc01d002e007c5f98013045642fc1c28077033207046328b3908ae1a743a1927480ef007456581a915dd005e00f8bf306ae004c24d821103ca2ccc042876301721b3c3958fa1018603547658e7d00ba005c15b405190ba3012017c0a92715007e0099281003e014403b808d005e14840094077805e014481c8013003e2a7c0988be50a422f9c1b78c9110aa41142b54051803e00bc00980510ab601dc0768199155e0d8c5568a7104362a8a076c077002600bc028855b003e2f6c58b8be717ca086c1b78a9e81cb194c2f0408d83322abc0c68aac80a301dc00f8051011a05fc0cc8aad14e22a8c5528aa1013e0e9a046c13117ca2f6c5f18b1717b209fc155407780a2007c017853b06b2062407880fd00ee06645578aa3154a2a841b183a50a66) (ReplayFast.packedGroup 6 0x1f0455a4049844e005e00b831323da005c1ba804b06ae2ccc081801706260cd415e849706e64c5c1ba8123275e19840858f890b02012485b81e3079a04140bc80ed043605a405886b91d69041600b837302461984085804906ae040c1898335057a1a6c1ba92d30a5604cc082942527e604aa082c133002e0c4c0918b33020a05dc9e0821682ef042c330862d08de184c12280b1262e3af2082c6150626004c0cb8b330136040c6138ad310964f043aa81d526460412099c0170626071c0af93c1184e086200bc10325a6005c0cc822b035e05e40a4813282d305dc1d28168809301240f44259a26a08ea07dc0030036451a069c2c91465032e07d80cb01a503a62ec80e905d9036634e869f1811032e06c80cb1d1502e620c80b8820b04141e6425384a60fcc10c425382f244940e2827303c240fc0af8375069a14d4129812e813f026c84e809e84a3140c1b4829883cb0bfc26f86b70a8e13aa0bfc36902fd072e015913909fe15341b883530f2a46cc29e842104ee4e748e382490eda0c1497e41a78842153c32e823f00a6117c05a92c4800f2264003418194ee000a0bfc2fb0d72133456d88350a064d9a08fc0470571047608f811d191a007e18b8315003d047e0f7811d03e24f9416b81ef023a07c41e68259023e12fc8bb817f076214f421e417f834e376c6f383f719f905ee12c92a0823b04740b8c013032d047616b812c8167047406a80b2823b390406d8e6881fb1c148d38351011a004c0818b3320c24a0c189819701421464879811d00421c6c0b880fd00ba3e24146912d04d904a6142801c8227044c138818105ee06aa089c1e905ee0aa2085c22b04ce060c18b838f03ca057c1b3817b0262099c0c183170e42044c35c854b0e1a215442c885b0f021d7493f82170162108c085801b02fe47b41d9827104120cd4116825123ce072c9d0812884cf064c0af409f813e071a12ec53723f504c689f8131062e0212098c085009604061ba91ec802f44a400d9129002e1d2413a809b0a7a021428c81010d6a04c2091c3090245096e449912e84b3096412e825b04ce396211ec23d0cce19947c3428ba04e3c52142c69f0d463342107c2850355044e08987250e46339a089c1130e42083a142c22d0c22007213bc53908421eca0d7c1af0332071a13acb3300bd031e31087d7018d094e30882530e050146245805084df1a7c7c9426784ba0f7c736425d84b2096c1fa83dd1cb5096e1fc83f70cd109661ad928f07f60f947f74195810606543d4423b8b3e47e211ac3cb078a13fa0b0c4e90469043612e8cc715ce0dbc0868cb904b6319c0b091b301e232c442e8cc4821b04343668160821b0434658825b18ce08ec1a7825d198e09640018cc515ce152c9089043186d043665884d104760974663825b18ce09640018305186e331411a810d15cd08ee12c80030476096c6338ae7021a33ac61b423b84ba331c12d8c67003a0584662825900060bfc11d8cb915ce152c8d98ee7007a153434f915d09a21aac8a688451dee0c2c61b425d82c2096c51d8c6684b70964001819515cd09660b0825917e6007212ccae7033205846338ae7198a28ec6638cb10a6a4f149418c3684ab135c23e8648849b0bfc11d424989060422123c59f00550906201849918f508f67cc8673203908d617d82348477151c35b84df086d08e634e8535287108d635c83690d3a13348d182851065089e18988028447153439287f480e301c45ac4091803a08b431b809084170d3498141eba5d61db40348052838314e493b41b98dda06e430983aa8373177c66341b7821e044455e41a38e4a46e20bad1990df905ce13c827102e5058e01b803523dd0526894817502920bc41118227052e06e400d8013020607040a890bf166641840cb81a3013614540428163099209740448130829305240db81b985f206640e241b7a25205d600f82f102470a24009810306ae065c7ae8f8902460bac0f581708293052489381b70416115c00d8175037207040a8834d27e6476a105d127036e017c00d838503820a5c0b181a302a101461f783a90fda082a00ec0511555000e00e8002809700740254233803a0c0a114c01d27e9089e00e93cc844700749864221803a276a10fc01d13dd086e00e8b108433007454a4217803a2efa107c01d19c5082e00e84f083d300745c141e5803a31220f0c01d15dd075e00e8a5283ab00745d641c7803a2b920e2c01d1575070e00e8aa88373007456541b7803a28c20d7c01d18c906ae00e8b1e835300745fc41a1803a284a0cdc01d17c1063600e8a5a830f00745104185803a299a0c1c01d14c9060600e8b2c82ff00745b24179803a29fa0bbc01d169d05d600e8b3882e700745b14169803a2d520b2c01d08f1058e00e8b9082c3007465f415f803a2c020a4c01d190104be00e8b02825700746614113803a3392076c01d16cd01460c98a1500a200748fa8c1080a30074608853b155603b439191b3182a2fa460b80f1181a0dbc02840ed83322f8a01fc03f27d61dc41ac812e807f168c0478359007e4f7c1bb835904221a6407685a327d60764162811319d61ca40a4806502560a3c22a81f7068217942d98de51bae371c6c583d523fd05266758113032e03b49f5863303b20ddc44e801d0006067c0c98875159e2a7c5628ad127c6421c3844113803a)) (q (ReplayFast.packedGroup 6 0xe6009800b080a3c3c2088f150076008c0008f1300b21b8c78d86dd1e3a47ac8958f17085219bc119400b8016008c00980011e263c3401c840b1e2a1ba42cc86e30dba3c2c78d8f1d017607bc7708f070b8e014476782b5085e3c5c216866f044e05944094051827a014201cc0010026105478993070bf23c2c37086e71e3a429c78d402d829e3b3a009c0011e26004c787812b0045004e01180011e2602540828f0d0f723c52005c0011e26137c26b800b0026075a005c0011e2606cc00580011e26137c89c8002801703340448e26800305ac0a2800b09f2008c0608f15081e102483f8f0d1e1e16642e2802d044e204440790a521ca0002016c145001613cc83f805d08123c3c2078f0d0072008c0608f15071a03b43378f1f1e2e157c2b0808703de065c783802d1cfe023c01080b71e3a128c77080eb224102de3d884530af602da016c869005900e60608f15028a038c2078f0d0b321024787800b09e63c2c01181ff0dbe1b9478f8f1d1e3641ac7908ee100723c62071c0c1040900c68138232801705140058f0f081205aa005c1c901820ee405c8031028a022427e4001842e00b473f800100b2016c86e8ee11e0e10a400581ef00063b3c0a68f0a8063072406083b901723c3401181451e2a126c04080870fb6038c3de90a5005a39fc04780310041038e2e281ea8063120c0a280c11e2a17141dc85990f7a1d6c8528815044e1984076846f00fe43740188ecf01c6133c39341c9828a103c0b5c0cd1c4d05160608f15028a389c0e48022828b030478a8023255204cc7868f0f230e0b8478d86d71e3903060608f0f019a389c209802324860b2c78640cd81ae008a060c023076a3b8420380c1019a05140f88f0702d617dc0e78f1d00ae1dbc16182cf1c4e00540f08f0d1d3a103422385c31d9d073e0668e27080e432c0028023002a47e4786416b819a389c2ec84070f2e3c3400a8022828b389c1c68f0b03fa05143f784f5095609dc00140cd818220c427a838d095609dc00183b51dc207ec78440c1876a03040668e9d02d6088c0e8416b82d6030478e85d9080e45c40fd8f1b0db63c2a0b5c0cd039e3a72066c023080e0e3403480e902d6389c00a8f0d0b5a11140668e7e82d7030478e840708aa3c642e4844709360ed4770850102de05ac7858ecf03e6079c78341d19e323c7477080af039e07ec0f981d105d63c1c134824f03d1073e0e780228183008c17090cb1c4e01a40608e9c844719fc78f41e183f6073e0608e26834706140c9812e80d72bcc1158ac7039e29ec0f0922f15ea0d4492f8ab70d72088c0d18803192a2a4418889d7154a020c1a5825100d5088e0e78a7b0446006c4eb422395e208ac56381cf14f60d4492f8ab705f608ac56381cf14f607841a8925f156e46cc11b903901e22a4457083f30a6e2a940419238839f08ac56381e104aa09c4579834d0446095c5788c2715c244e429c8ad915ea0db431c81cf0cee072c2798aed0a8e1d1c715425784aa09c41158ac703c21c94401831100da020c7cf422395e608ac56381e10c12184430a8af115c21c9464a82230d0e0c9a12acaf304562b1c54881e104aa0ffc578425584562b1c548837303c209fc8d98ee706a600f404d91ed207e467c0368083021236749d18207217908ee1e183fc84570df40f0811b045508de0f08a3b1dce40e457a809b0cb22b82115c19f13ad046608c91da82cb1c5c0b2422787a617c210bc3d3077907ae1e983ba82cb0f4c0b241e388d20f320eac4ef0799072e23a83cc80eb01d41e641b389ba0f320d7c3e5079905de1f183cc82d30f841e6413387be0f32095c3dd079904561eb83cc820b0fd41e6406f89ae01ba076c80d0515039e1b18254818f154c06340c5826e0534779409587d20f3203cd039000501960329184805f01e41e64029812a1984014802f06d20b1400191b301e214ec51d913909a203142cf8197025a1b3c8d88857213e039c4eb885d13bd039e35e854b022a356c97a8276818b108489c90391dce46cc01e853b06a628ec015827701ce13fc3b691c703d602d4a019157047649da04ac02f0052000c81c921513e22774534924510aa41149c58a54805f28ec095802f14762784014853b08ea0f342cf8197018a09f452c402f800640e451d89f514da485453586111dce09fc1a68029005e0fcc7c08a170d3e42c47c2402f800609fc16289e10d2e026c50380b10d821dd43ab877d1e6645840cb86330a9a4bea014c02f020a000c81c8ee7236600f429d9139084200a401581cb13ca289427f827f01da471c33589f68053000c89c84d1005e46cc078853b0b3e065c0148a2500de2872014c3711dce000c29d859f032e29dc89c84d1005e041481c809b236603c41a9802914ae27ac4eb827f069a1844a1688550eee4114117833f0dfe06cc507869b113500a635b854707a6153c001847d00de277c4f9942d04fe215c42c909f0f0212941dc86af00a602bc04a82570d32281401487b104c63d12037c85d00de1a7429a831b0fc248aa017c003207246cc078853b1476289c4fa81cb2272167c268819714da00bc52c410594760414095d21514d5041690a8003236603c451189dd22720dbc53481cb09e6065c42e8a5481db0f3423a8639268a209482092510a06187441487370bde08dc53989cf00f213bc2008ab7074a) (ReplayFast.packedGroup 6 0x3d54751801d0092188ca224071807206d44038fa4809b05bc7b6403980664a9435091671f0a089480b4027804603b401d9167001b3e947d692971c89002e02d8626800300040f881fb027a16bc2d685a90bf2008c076800d004e01d42dd875f20aa4394026800b1cae38bc03d816503a625dc0b382c5048a4b8c709400b8bf217dc2d6813d03f607c400085af0046003400580270b5600ec07685a900ea16ec3af905521ca01343b387b7252e3b64246859100e210a401c802f000501367268f4f1f96013426082c5025e126c97386bb00a1009e00685af027a008c00081f103f616b42d485f90b260ed405f8fd91c9a3d3c77d8225004e3f7c02484b709fd02fe00683b500f616b400085a90bf20124017811d000501ee006800b0b5e04f40fd85ad01da008c00085a90b56398c7338e1d1c4a16ec152848d01c21d943a880f8801b16bc09e81fb0b5a03b4011800103e216a42d585f70bf215ec2c98057017e06340068e631cbe16ec24487670f6e0eb421481730262199c01c8e6500061154044400d817e015c03d8f55200616ec3af90552436401422a8eb9001a1bd416285d1201244b407440bf80ae3f647268f4f0b761d7c82a921b1fb6115405f8eb080af015c7ea8e4d035e3f2a02bc05700f64a5c7f640579cae045472f400b82da002c091805680e316bc09e8023000207ec2d680ed0bf216a403a85bb0ece1edc2c980710759015e2d7813d004600040fd85ad01da17e42d480750b761d7c87290550006140402b84fe80eb05ac7ec4057893607c40fd813d0b5a17e402b8e571c5e016c0974057893617e409e802b03f616b400081f100ea015c90d8019025e3fe42b0813f1dfa12ec257805108a617443d68eb6824716a42d6816d0bf204760e0850080af3d3c94b8f52803304747ed400b82da07ec09e85ad0b5217e41da800b0a3200644048500801716b42d492770bf200ac005401982da000c28085610245002e0b68003027a07ec2fc8178800307c40fd813d0b5e16b42d485ab0bee17e42c980011eda3e140058f7d1e8238dc0b783b51dd60064769816d027e0ed47758f811eda069406681391f0e1a2c2e885a700ae18342924139846a432a00cc48d027200620b9c0710bf207ec09e817302fd0636733807b200d05fe015854f085214ec08d80030aca05e6067808882e7153c21481fb027a16a42fb85f90af215dc18b8311000605cc0a183510bca28ec32f92b508a2022601780891c6d05ce2148ee723664fc48c740718b5e04f401185f9090e10a40fd85a90bee05ac0b78173044a01c20b9c5f9027a07ec0f885af00460874952875f20aa05bc0b985a90852121c2fb85790aee0d642f2865f1476046c001819300d505ce0b98e571c5e434c7324173a52e047490d8f5282df38dc94b8f7482d71ab47f84165a52e1304717414583aa1a7c443413d8bee17e409e814502b3078c086414f85c23e520a2c5ad0bee04f40a281308293046c00141458b52070209ec5f9039504be1e085d31c5e4a5c7a741239e0604fc735411da52e00547f9403b80763fd473392971fb9044e954929d1ccd042e355901701063af40c780ea82070e7c41d8c390c222ca2076c023285600cc726403b80763f440b48e528077005401d402d805a1eaa075d0031fe24b4477f40e981d23fa480580151ce103a60748fe124763952074c09500f639aa071c3070a7644941ca853b224a048c0a482dd0a021b5206cc24d026e079204fc3571e55013e1a9817904e2082404f813119d647a40e2810b025e0d3402787c71e62071a027c0f10d72013c0e1810304424e34035404f850e013c34f82f70f0d027e0bc820904e2027c12981c30692036430482310ef6212c0af825303860cfc0bc40d981c605e413f815f0c2209bc0bc815f0c220d2434d86ff10961dec074809b0d820362074d09d02f2071c06c8c2702bd038e0bc827f00da057c308826e81b349fc10c40c189d205fa05ac0d313a2030433a8221032e02d44e5835f13be0d1c1158535023215fc0788097139902d6069865d044208fc4ef855113a21ac40018221259e02d429c85650456134429a838103ea2732060c0c10441034e03c8029031a087c0eb8353000614f40c1834d194e0462067c06901d1033643a80290261030684880028177278405d8199146d02ee0148184816f04248f7408f81a60b2413f89e68113030c06d8e1280b3022402c801b01aa030c067808f020602ea047d28100350226941801a8073006c07e92810071016600d92830036033c06180d501fa0d4c7988017233e02ea024c059011203f41a98049233e00e2024c0590112023c06d80cf0186035407e80b7017642fc02440bb862e03f411486ab0226391c75792ff1d1902de1a98373223a40f40b782290d56399a047d28300b1022627a817080b3046c00d40519fbe3fdc94b8e68807739749218e668037006c02f90bf002d00e6098817304fe086a018c12905021ea2016c6bb0d6e313a009c6bb0d6e0364628400b801648ec04a8e32801738dc03d8f6c800305ac01880011e2600b401c80130016104478a80011e261b8c36e8f1b22f23c7201cc03100023c4c0ac8f0a8063004c00584111e2a00047898f3500723b84009800b080a3c3c2088f15004600047898089023a000c783842900b600c43718f1f1e361b7478e82db229d))) (q (q (ReplayFast.packedGroup 6 0xb600b83592465007e367812d003e3be47b388a1050206da00fc12d048200b412d82811dd1006e8598016802733ac00b83731dce028424f91b306b20844009801b003e07bc01d90bd00da020c681401f802e28ec81c91b301e2127c178801b003e00c401483db0d92114c024819700962afc0288a9c8097005c51d91b307b61b2481c84530092065c319803101e2127c178801b003e00a4158806a8093005c018853b0a9a02941238528803f2c245578aeb04ba2b0200dc0170062016a000c0010bf9006634f919921bd005e00d83530086005c00c8059003e08a4355911d015238fc7c2805d01a2452c74240198032064c00c805f002f012400d835323d2449481f8017066a0dcc188801922aa0e3c0c9804f03763e0c07791ac802f005c00d40198442012400c81852252034c001853d0a9601241cd919d22a6090c10f8271016218cc0ce404980360124141804a809301a400184210036034c2a9807f02a6012414b8f31213a14f42c2833280930214038806900e601241f99152809301cc03a80710262094c81f80b106ea012203ac06900f201ce00b807180e601c40cd8069034203f410781ab06a60244425877b00ea467c154407581fa06ac1a68c270d824e240d44073845a01c40348151002e060a038c37d003501a68938069240a012a034c19300bf449c02f8ceb0389017e0c9815f03860bd4035405b832600a2026c111021e2b0455f806f156d010e021817119d604b4026831100be004c036822900e1013602d804302e20134069403fa07200fa02fc04302e204fc069405b8026010c0b884fc808702f406b80d51d4a004c675835300b6010c02f8373070e0bc403481870306000c0d08f3101e20f1c0eb40698326052c0e1815f038a0f1c035405f8086016c06a8ceb25c6017c81c8003029604fc40c8ecc8087016c06b80c9002601cc1a9813501fa467c18b82290d5644c42918069213a3cc40538067008501a607d8e9080b7004c675855300b6005e85f80fd002d016e18883f300264b8c034903900b6000a034c3f322aa44c418880af009e064c001909d014e01d40349219071e19fc411407582624814024405f8a4644c405b931710323cc2021c1fd0406010c65040138a76004c0518028802714ec017859f19d604d451d8073032e04b402f86cf0166096c036801300e303547764013832e0c44009405f99d604d4096805b81ae04fc0aa8ef280a30d2c34f81e4809b055c2b7404984f2068c0c9854b0c72067410f403b837a076c0104039a47604ac04a8e4a806f0bfc0a240339f8a3eac9488fb080632fcc046402783be0bba011d34b02f9007627c8003212213cc05d801d01a6065c03c8663285a21548228199146a4e2c4f3401d81a603dc51640198032006e00d9128803315b49b4805f225100361a78311207e06eca0d919323c5002e0b08137018100260e581588003002400085f700fd00262a7861f000316bc09e80e101d2008c2b0801d0e0e17e401580010b5a16a42d58577001200cc1dc800d0016009c01d875f1036013401880190e261b6c02840318c02172c31d400b801a00cc1dc85770bf216ac2d485ad027a000401580e101d215842d78023001200742fb859303e600e43af905521ca206c05f8031006e126c389800b00f500e601c8071044a3db2018c1f300660ee407080e9003a1c8c2d58001027a16bc2d685f70bf202fc01b871325ce1174162805d098246bc7ad82bf006100de0f9800d0b520384074801d0e4600042d585f70bf208fc33887f1028600d487182eb023612d2006c033077215dc2fc85ab0b5216b409e80010056038407485610b5e008c004857b1f4a00347b181f313163d243af85d300b6415487283c1241a126c16286d10cad00ce2fc85a90b5a04f400080e101d2070400e872300663eb41da811b1de6000c09f80c51c8a3b5c0318820806717e42d485ad027a00ac07080e90ac2070400e87230066033c08d800302aa053472b8ed9006e5112019c5a90b5a04f407080e90382007439180331d6e0ed403a8e9a80670384074801d0bf216ac2d485ad027a00042d781c10e4600cc02480eb02aa0522075c3b51c4a01d60a08148809302f472b403383e600cc0618f7480670ed4418806309ea1b0c8d782bf096900260e084d11f6a405c0048ff101d6033c0a08ebd000602f427a88311cc500267ec803322ce1d7c8729055077201d40f98f5700921d4c260849b1dfe0b1400440e9a266038600085f70e5e040400e40998a7a49da024c00b0db6053c7f8401d809216a409e801d0aee17e40008fb50b5a3f642d780230b56405c01991671f021d7c87290550bee0384373809901aa398a04cc1f31eae400c04c87530016130477f849b058a493a04cd0030ac200ac7f880cf021500762fb872906a616a42d780010bee1c9c39491e30b5a07040dc801d0af215dc1c3925f0b7e20b408186b9047901262fb8726803b00042d785ab0bee012404c80e1003902662fb8001027a16ac14b81291f6d01262fc85f70b5616a42d685af027a0004024913302610126098802303820434070801d05420a7c7ee8f851db610c4748803d0092026406a94451ccd0386a0d903f0e51006600c8e64817f3d8c7b68f411eea045402d875309823df488f8eeb058a3e1c25d92e680f73d3c7ad8f531eb20454150863f0cce) (ReplayFast.packedGroup 6 0x560018031000a0052025c19300b6012a027c2890c160de436382130faa0ba200fc20d083e03a411740018dee02fc000801e80271bdc0164007800e004a006c0070019002600380088097001c0664047800e023a01dc0070b2d00de0039192806b001c43a4033800e2b32017c0510a5100b60038728804f28d404389e7041628b2002c0770056108400f84b1238e0004013807105c6001200ec3a3002e121a000c0e50842016c016801d0962471c24080c105464cec000914a804f00b40134029800e014405f8421003e00a4291944501164ad48a5934108aa00040324029884200b48e34027800e028a012c007010900862a380e6803b00b4230401b8062092a005c05b0051001e028803300b600740018193009e0484018803b000e011c0cb800b15622b440688025153e1f0c00d830701fe0084072401d80a200ec003805b003a013c0038047032e064c56890390242009653a834d00de01aa003c051015e013c02d84d100b2001c0178ceb0152048401a8003145a274451b8a0b2416210c82092c90d6200dc0788125004a017c053832f065a049c013403780b6000c01580df08f602f201ac05b009e1ea409086ab09a2064c5638a9f0a6a012a017c0070d560164268804f0016016c05b8c231792306c50c87a9096a0c6407984390a6a3edc9548036800f001c027800b00b602dc50c81931561001e02c802b009e33ac05483070512038c9958357012e001c08f8053005e064c5638057158a121c0f18e4d1f4a00d40a08efa80af016402d843d0132033c063405380a2016c027800313a228dc03c89f903ea152c4f382710162067431982352431013e028805b00a602a40cc819f000602ec03d836309a2013c03c822b13be272429a92b90d3a09ec4218849125e15fc82087e105e2273404b81f501e2049c0ef849305d6142c931404f80a2016c0cf804e803b007427f4055804a463c036400785120c1c02d81d9000e1f548ad40218bf60284010883e80a7002c02d819f0332273a025c0f3006e10e49548113012a3b6a005c051001600ce02580328017002c0cf800b00a60144162805b0006018c05d86b900f600b417c835d207202ac1a2827b07061e8c820870b07360d52029c05100b6013e001807b003a0392023c05b009d002e02d807f001628d40018a2d008e2154822938b0995011e03f800b00b602ec92289d08017064c035819302421a740058ad080830164243401581ca007a002c00500ae00b402c93e50122431c2eb80e10879001600a801f00031084028845b00ce0014240805901160004023915f0401000602c800100a50056240848300a6005402c8041000302e42ea80008083120c240801500b200b4210805300a2116c0208839011607dc291401580a61084028845b005a05ec00a85d50b5a010402a91c90899000621093310172031c000404d81a6029409b804d032d034e02d812d0d9e3bbc06d8f00810f28d430889e6808301042e04021810e020401040c980b200ea055c4d113d6279406489f2814b016c0694035a1c6057401a805e8073039401c404f8156013c052406f8d6e0734037813b234503ae078809681d31ebc9da40e580b613fa070c0f5075e00aa00ac4170029036603a80531e4e02f206bc34f023d0356135858e808b0f0c02240d18d3e0d2c06c40cf890213fa00ec05b0006007403d40ab809e193c342405b80b600ea022c17b082e0114055405b80b605c2064c6b9047102de018804b016d02562c291ae804700c403883530b0a008a02bc02b017900ce018803280730254064401580ae00e402b80151c9e490c72c40cb8d6e02ea00ac05702d200547e64095812a04140654095819e04ac04a8fce819f3f5c08a8fee819703240bb92991f9502ae2d680aa819303247ea8fcd02663f8a064c0c91fda4a4480040c9a4864aa47fd40178476005a00ec01d002d03160c080168183069c00b40bf822e005a014c029002d02f613b8016816f49a400b40afa2ba005a055c259002d025e04b8016815318bc00b40a5864e005a051c80b002d02464518016811b28ec00b408b8db2005a042c3bf002d01fe159801680a7014c00b407ba4aa005a03bc59f002d01d653b801680e71e0c00b4071a366005a036ce2d002d01a6773801680c7424400b405f8fee005a02ed0bb002d016e27a801680b313cc00b40518a9e005a027c71f002d012e3928016807f1c8c00b40338ad2005a018c53b002d00b629c8016803f44e400b4011802e00441ac821103b2007c2ad802d26de1be434a834104c2097c01d92ad08b900b600b801f0022076c0de803106b200b43558293056e0424a1d402d83ba06c495e81ed0bca06b4341401f803e005a012d233002d004e562860f1599004600b8031007e004c18c84b500221aac06580ab0006065403b401f802600c40168585003e005c1ac82110a76223c827818b217a0ada00fd1f5002d004600b803b007e004c0188359042206f400884f30812104c25a8319032e1aac0ff8025037e01240168033021242f41bd86cf052617a410a801e8093005c01880788067005c01286ab007e00c40098197063212d41ac8211005a042485e837b0d9e0a4c0d6801e8023005c0de803106b2084429d9445011609a413280630312005c008803f002600c486184b50632039432d904f000200ca01dd133002d)) (q (ReplayFast.packedGroup 4 0x7650d8006801f003c0648017802e001a00cc04d003e035200bc01f011a33ac0cb826b0099003e09a800700e202340348ceb02c6008c015903f07e620840a38311066a003c03080d7002e07fc01c81bb005202b200bc1f90076506a003c19f003e005c00c806b09d22b3c5628033000e1a7429a846f270a21243f0801d05e2011c144932b004e41c42498495032e1444a0c8a75235a013c01b802d00824092013c14d003b007c567801900d61a7400380170a6a13a40ba85eb01d6007c567869d000e4e1442487e1158a14d48388495003a065a00bc01f003201ac274819f159e2a7c562803305fe03cc21c815b08de0e8c2438017032d006600f802700d613a409a819f006a048481c8a9f14ea056c30882ff00920062013d039004d011e00f83010f89009e1ab806d0136025c0788047003e01ac2748135033e00d40908027156229d434e8535063e0bec308817502320126a0b80bf032d011e1ab807500da026c016809f040e009e00f806b026a067c01a812114ea1a749d1401780b2005c04881fb1f65007e0c980510062007c03b8196803f066402d800b0096014402489e7146a0d3404380470006014c00980bd08f610a4516802709ae14d40c8869d1092212c3f0877b091e02741d1805d0136007c118405380b60312028c05b0326) (q (ReplayFast.packedGroup 3 0x1c00180010169001e0058007000a0024012805b0196065a005c005003e001c0058009004a016c0cb806b0006274405d80dd004218c44e683b90036020406c80b28017001c00980728013016c0028014800f002c002c00700e2007c008806b09d2001c00e803f224a00640078005001a17d402c80090111003600280070022041c034800d228d00160088007003a00fc892801900620012008c007026a005c018835300d200f41248023005600bc0498011000a4bb2011c023002d004600f800706a2003c09a86ab01060154008913100f9008e00780590089007600e800f000e04d402190a91c860dcc06188191c35) (ReplayFast.packedGroup 0 0x2801f00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30608 : (runProg 6 (evenMask 217) (s30608,get4 s30608 0) p30608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R Z7797 u104 104),(R u1 Z3 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4973,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1844,(R Z5632 u106 106),Z1844,Z1844⟩,⟨(R u49 Z2682 49),(R Z6688 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4087,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u8 Z1221 8),(R Z5218 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2121 109),Z5746,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R Z6951 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z496 78),Z4370,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1432 60),(R (R Z5305 u79 79) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6016,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3181 u64 64),(R Z7375 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4595 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u16 Z1623 16),Z5526,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R (R Z7662 u88 88) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7816 u64 64) u104 104),(R u65 Z34 65)⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5659,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z6766,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z281 78),(R Z4195 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1322,(R Z5237 u79 79),Z1322,Z1322⟩,⟨Z2199,Z5779,Z2199,Z2199⟩,⟨(R u60 Z2960 60),(R Z7095 u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z547,Z4452,Z547,Z547⟩,⟨(R u29 Z1471 29),Z5439,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z6124 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3299,(R Z7514 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4666 u106 106) u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R (R Z7687 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R Z5019 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨(R Z2812 u39 39),(R Z6827 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4226 u79 79) u106 106),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1358,(R Z5257 u79 79),Z1358,Z1358⟩,⟨Z2232,(R Z5809 u126 126),Z2232,Z2232⟩,⟨Z3038,(R Z7150 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z571 16),Z4514,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5464,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),Z6224,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z7570 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z923 84),Z4718,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1791 u39 39),Z5580,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,(R Z7717 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4055 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z5046,Z1192,Z1192⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5718 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2840,(R Z6857 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R (R Z5278 u79 79) u106 106),Z1404,Z1404⟩,⟨Z2253,(R Z5862 u126 126),Z2253,Z2253⟩,⟨(R u60 Z3062 60),(R Z7308 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z595,Z4551,Z595,Z595⟩,⟨(R u29 Z1556 29),(R Z5497 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,(R Z6356 u88 88),Z2473,Z2473⟩,⟨Z3489,(R Z7631 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z972 84),(R Z4936 u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6620 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,(R (R Z7747 u64 64) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7801 u104 104),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4979,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R Z5637 u106 106),Z1853,Z1853⟩,⟨Z2734,Z6704,Z2734,Z2734⟩⟩,⟨⟨(R u84 Z187 84),Z4101,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1281 93),(R Z5223 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z5754 u106 106),Z2150,Z2150⟩,⟨Z2893,(R (R Z6981 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z509 u106 106),(R Z4394 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1442,(R (R Z5312 u79 79) u126 126),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3232 u64 64),(R Z7493 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4603,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1654 u88 88),Z5531,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R Z7831 u64 64),(R u1 Z39 1)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R Z2781 u126 126),(R Z6798 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z292,(R Z4202 u79 79),Z292,Z292⟩,⟨Z1330,(R Z5242 u79 79),Z1330,Z1330⟩,⟨Z2212,Z5785,Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7115 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4470,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6140 u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7531 u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4687 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6508,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3617,Z7694,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨(R Z1971 u104 104),(R Z5700 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,(R Z6838 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4234 u79 79),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1369,(R Z5262 u79 79),Z1369,Z1369⟩,⟨Z2238,(R Z5816 u126 126),Z2238,Z2238⟩,⟨Z3045,Z7170,Z3045,Z3045⟩⟩,⟨⟨Z575,Z4519,Z575,Z575⟩,⟨(R u29 Z1505 29),(R Z5471 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6252,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R Z7580 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z934,(R Z4922 u79 79),Z934,Z934⟩,⟨(R u103 Z1808 103),Z5587,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R Z6572 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3656,(R Z7731 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z5052 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2043 8),(R Z5723 u126 126),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2846,(R Z6861 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4327,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5283 u79 79) u126 126),Z1409,Z1409⟩,⟨(R u60 Z2258 60),Z5956,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),(R Z7332 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z605,(R Z4563 u106 106),Z605,Z605⟩,⟨(R u29 Z1566 29),(R Z5504 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6380,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3496,(R (R Z7642 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1017 84),Z4956,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,Z5608,Z1829,Z1829⟩,⟨Z2626,Z6636,Z2626,Z2626⟩,⟨Z3719,(R Z7753 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7805 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4985,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z5643,Z1860,Z1860⟩,⟨Z2749,(R Z6730 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z5228 u79 79) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z5760,Z2158,Z2158⟩,⟨(R u113 Z2928 113),(R Z7013 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4418,Z522,Z522⟩,⟨(R u84 Z1450 84),Z5426,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z6064,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,(R (R Z7504 u88 88) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4608,Z750,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),Z5537,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6460 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R (R Z7677 u64 64) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7852 u64 64),(R u1 Z44 1)⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨Z1943,Z5671,Z1943,Z1943⟩,⟨(R Z2786 u126 126),(R Z6818 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4210 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1345,(R Z5247 u79 79),Z1345,Z1345⟩,⟨Z2220,(R Z5798 u106 106),Z2220,Z2220⟩,⟨Z2999,(R Z7129 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z563 u79 79),Z4492,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1486 93),(R Z5452 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6164,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R Z7541 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z5570 u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R Z7704 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,(R Z5036 u106 106),Z1169,Z1169⟩,⟨(R u103 Z2016 103),(R Z5707 u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,Z6842,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4240 u79 79),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1382,(R Z5267 u79 79),Z1382,Z1382⟩,⟨Z2242,(R (R Z5848 u106 106) u126 126),Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R Z7207 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R u93 Z1528 93),Z5477,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6268,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,Z7590,Z3417,Z3417⟩⟩,⟨⟨(R Z958 u20 20),(R Z4926 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,⟨(R u8 Z1204 8),(R Z5209 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2047,(R (R Z5736 u106 106) u126 126),Z2047,Z2047⟩,⟨Z2853,(R Z6868 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1413,(R (R Z5294 u79 79) u106 106),Z1413,Z1413⟩,⟨Z2264,(R Z5984 u88 88),Z2264,Z2264⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7342 u64 64) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4570,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),Z5511,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6396,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R Z7646 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1024 84),Z4962,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,(R Z5615 u126 126),Z1833,Z1833⟩,⟨(R Z2651 u20 20),(R Z6652 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3735,(R Z7771 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R Z7810 u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4991,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z5653,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2757,Z6746,Z2757,Z2757⟩⟩,⟨⟨(R Z244 u77 77),(R Z4115 u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1309,(R (R Z5233 u79 79) u126 126),Z1309,Z1309⟩,⟨Z2162,(R Z5773 u106 106),Z2162,Z2162⟩,⟨Z2942,(R Z7056 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z536,(R Z4442 u106 106),Z536,Z536⟩,⟨(R Z1462 u124 124),Z5433,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z6084,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R Z7508 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4651 u106 106),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6476 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R Z7683 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨Z1948,(R Z5678 u126 126),Z1948,Z1948⟩,⟨Z2796,(R Z6822 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4215 u79 79),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1354,(R Z5252 u79 79),Z1354,Z1354⟩,⟨Z2224,Z5803,Z2224,Z2224⟩,⟨(R u60 Z3006 60),(R Z7145 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z567,Z4498,Z567,Z567⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R (R Z7545 u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z907 u20 20),Z4707,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,(R Z5575 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z6540 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7710 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,(R Z5041 u106 106),Z1173,Z1173⟩,⟨(R (R u103 Z2024 103) u104 104),Z5712,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6849,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4250 u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1395,(R Z5272 u79 79),Z1395,Z1395⟩,⟨Z2246,(R Z5855 u126 126),Z2246,Z2246⟩,⟨(R u60 Z3055 60),(R Z7257 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4539,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5492 u106 106) u126 126),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3462,(R Z7608 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z967 84),(R Z4931 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z6604 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3689,(R Z7743 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4080,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1211 8),(R Z5213 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2051 u39 39),(R Z5741 u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2865 u64 64),Z6881,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z484 u14 14),Z4355,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1420 60),(R Z5299 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2286,(R Z6000 u104 104),Z2286,Z2286⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7351,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4583 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3530,(R Z7654 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u84 Z1031 84),Z4968,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,Z5620,Z1837,Z1837⟩,⟨(R u84 Z2670 84),Z6668,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3756,(R (R Z7775 u64 64) u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7798 u104 104),(R u1 Z18 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4974,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1846,(R Z5633 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z6692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4088,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1223 u20 20),(R (R Z5220 u79 79) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2122 109),(R Z5748 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6971 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z497 78),Z4374,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R Z1434 u20 20),(R Z5306 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2297 45),Z6020,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),(R (R Z7376 u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4596 u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1628 u64 64),Z5527,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R (R Z7663 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z7820,Z35⟩,⟨Z1107,Z4998,Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R Z5661 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6770,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z282 78),(R Z4196 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1323,(R Z5238 u79 79),Z1323,Z1323⟩,⟨Z2209,(R Z5781 u126 126),Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R Z7099 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z548,Z4454,Z548,Z548⟩,⟨(R u29 Z1473 29),(R Z5441 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,Z7522,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4667 u106 106) u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1712,(R Z5549 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6496,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7688,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z5020,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,Z5694,Z1967,Z1967⟩,⟨(R Z2813 u39 39),(R (R Z6828 u64 64) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4227 u79 79) u106 106),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1359,(R Z5258 u79 79),Z1359,Z1359⟩,⟨Z2235,Z5810,Z2235,Z2235⟩,⟨Z3042,(R (R Z7151 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z572 16),Z4515,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1501 29),(R Z5466 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6240,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,(R Z7575 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z924 84),Z4719,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),(R Z5582 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3651,Z7720,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5047,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z5719,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,(R Z6858 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4319,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5279 u79 79),Z1406,Z1406⟩,⟨(R u60 Z2254 60),(R Z5864 u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),(R Z7312 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨(R u29 Z1557 29),Z5499,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u104 104),Z6360,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3491,(R (R Z7635 u88 88) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z979,Z4953,Z979,Z979⟩,⟨Z1826,Z5604,Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R Z6624 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3712,Z7748,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7802 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),Z4980,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨Z2737,(R Z6708 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R Z189 u72 72),Z4102,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5224 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6984 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u84 Z1444 84),Z5420,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3233 u64 64),(R Z7501 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4604,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z5532,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6448 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7670 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7841 u64 64),(R u1 Z41 1)⟩,⟨Z1116,Z5003,Z1116,Z1116⟩,⟨Z1930,Z5667,Z1930,Z1930⟩,⟨(R Z2782 u126 126),(R Z6805 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4203 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1335,(R Z5243 u79 79),Z1335,Z1335⟩,⟨Z2217,(R Z5788 u126 126),Z2217,Z2217⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7116 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z560 u79 79),Z4474,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1483 29),(R Z5447 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6144,Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u126 126),Z7532,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4691,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5557 u126 126),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R Z7696 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z5025,Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z5701,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),Z6839,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4235 u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1370,(R Z5263 u79 79),Z1370,Z1370⟩,⟨Z2239,(R Z5838 u106 106),Z2239,Z2239⟩,⟨(R Z3046 u124 124),(R Z7172 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4526 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),Z5472,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6256,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4923 u79 79),Z936,Z936⟩,⟨(R u103 Z1809 103),Z5588,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),Z6576,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3660,(R Z7733 u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5053,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2044,(R Z5732 u106 106),Z2044,Z2044⟩,⟨Z2847,(R (R Z6862 u64 64) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z4330,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R Z5284 u79 79),Z1410,Z1410⟩,⟨(R u60 Z2259 60),Z5968,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7335 u88 88) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z606,(R Z4564 u106 106),Z606,Z606⟩,⟨(R u29 Z1567 29),Z5505,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6384,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3498,(R Z7643 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4959 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,(R Z5610 u106 106),Z1830,Z1830⟩,⟨Z2628,Z6640,Z2628,Z2628⟩,⟨Z3722,(R Z7767 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R (R Z7807 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4986,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R Z5645 u126 126),Z1864,Z1864⟩,⟨Z2750,(R Z6740 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R Z5229 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,(R Z5769 u106 106),Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z7028,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4426,Z525,Z525⟩,⟨Z1451,Z5427,Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7505 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4614 u126 126),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z6464 u88 88) u104 104),Z2522,Z2522⟩,⟨Z3578,(R Z7679 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z5008,Z1121,Z1121⟩,⟨Z1945,(R Z5673 u106 106),Z1945,Z1945⟩,⟨Z2787,(R Z6819 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),(R Z4211 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,(R Z5248 u79 79),Z1348,Z1348⟩,⟨Z2221,(R (R Z5800 u106 106) u126 126),Z2221,Z2221⟩,⟨(R u60 Z3000 60),Z7132,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4494,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),Z5454,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z6168 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z7542 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z4702 u126 126),Z883,Z883⟩,⟨Z1761,(R Z5571 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6528,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R Z7705 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R Z5037 u106 106),Z1170,Z1170⟩,⟨(R u103 Z2019 103),Z5708,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2823 103),Z6845,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4246 u79 79) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,(R Z5268 u79 79),Z1383,Z1383⟩,⟨Z2243,(R Z5849 u106 106),Z2243,Z2243⟩,⟨(R Z3050 u124 124),(R (R Z7230 u88 88) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z581,Z4535,Z581,Z581⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5480,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6272,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3422,(R Z7597 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z959 u20 20),(R Z4927 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z5594,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3674,(R Z7740 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,⟨Z1205,(R Z5210 u79 79),Z1205,Z1205⟩,⟨(R u8 Z2048 8),(R Z5737 u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2856,Z6871,Z2856,Z2856⟩⟩,⟨⟨Z475,Z4351,Z475,Z475⟩,⟨Z1414,(R (R (R Z5296 u79 79) u106 106) u126 126),Z1414,Z1414⟩,⟨Z2273,Z5988,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7345 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4571,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5514 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),(R Z6400 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R (R Z7651 u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4964 u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,Z5616,Z1834,Z1834⟩,⟨(R u84 Z2661 84),Z6656,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3737,(R Z7772 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3818,(R (R Z7811 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1091,Z4992,Z1091,Z1091⟩,⟨(R Z1869 u104 104),(R Z5656 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2763,(R Z6747 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z247,(R Z4116 u126 126),Z247,Z247⟩,⟨Z1315,(R Z5234 u79 79),Z1315,Z1315⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z2946,(R Z7060 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z541,(R Z4443 u106 106),Z541,Z541⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R Z7509 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4655 u106 106),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6480 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R (R Z7684 u64 64) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R Z5014 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(R Z5688 u106 106),Z1949,Z1949⟩,⟨(R Z2808 u39 39),(R Z6823 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4216 u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1355,(R Z5253 u79 79),Z1355,Z1355⟩,⟨Z2225,(R Z5805 u126 126),Z2225,Z2225⟩,⟨(R u60 Z3009 60),(R Z7146 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,(R Z4506 u126 126),Z568,Z568⟩,⟨(R u93 Z1493 93),Z5460,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6196,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3331,Z7553,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z920 84),Z4708,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1786 u39 39),Z5576,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),Z6544,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R (R Z7711 u64 64) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z5713,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6850,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4251 u79 79),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1396,(R Z5273 u79 79),Z1396,Z1396⟩,⟨(R u60 Z2248 60),Z5856,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),(R Z7269 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z585,(R Z4546 u126 126),Z585,Z585⟩,⟨Z1553,(R Z5493 u106 106),Z1553,Z1553⟩,⟨(R u16 Z2453 16),Z6288,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3463,(R Z7609 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z968 84),(R Z4932 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R Z6608 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3691,(R Z7744 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4082,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u8 Z1215 8),(R (R Z5215 u79 79) u106 106),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R Z2866 u64 64),(R Z6882 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4362 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1423 60),(R (R Z5301 u79 79) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6004,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7354 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4586,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R Z7659 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1035 84),Z4969,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,Z5621,Z1838,Z1838⟩,⟨(R u84 Z2673 84),(R Z6672 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3758,Z7776,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7799 u104 104),(R u65 Z19 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4977 u126 126),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1848,(R Z5634 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z6696,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z182,(R Z4095 u106 106),Z182,Z182⟩,⟨Z1254,(R Z5221 u79 79),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5749,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6979 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z499,Z4375,Z499,Z499⟩,⟨Z1440,(R (R Z5308 u79 79) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6024,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7395,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4599,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1639,Z5528,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R (R Z7664 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R Z7826 u64 64),(R u1 Z37 1)⟩,⟨Z1108,(R Z5000 u126 126),Z1108,Z1108⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5662,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z6771 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z290 78),(R Z4198 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1327,(R (R Z5240 u79 79) u106 106),Z1327,Z1327⟩,⟨Z2210,Z5782,Z2210,Z2210⟩,⟨Z2965,(R (R Z7110 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z554,(R Z4462 u126 126),Z554,Z554⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R Z7523 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4671 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5552 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6500,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R Z7689 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R Z5022 u106 106),Z1148,Z1148⟩,⟨Z1968,Z5697,Z1968,Z1968⟩,⟨Z2815,(R Z6831 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4229 u79 79),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1360,(R Z5259 u79 79),Z1360,Z1360⟩,⟨Z2236,(R Z5812 u126 126),Z2236,Z2236⟩,⟨Z3043,Z7155,Z3043,Z3043⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u29 Z1502 29),Z5468,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z7576 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z926,(R Z4730 u126 126),Z926,Z926⟩,⟨(R u103 Z1798 103),Z5583,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3653,(R Z7722 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5049 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,Z5720,Z2041,Z2041⟩,⟨Z2843,(R Z6859 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5280 u79 79),Z1407,Z1407⟩,⟨Z2255,(R Z5868 u126 126),Z2255,Z2255⟩,⟨(R u60 Z3067 60),(R Z7320 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z600,Z4555,Z600,Z600⟩,⟨(R u29 Z1564 29),(R Z5501 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6372 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3493,(R Z7640 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z980,Z4954,Z980,Z980⟩,⟨Z1827,(R Z5606 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3716,Z7749,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7803 u104 104),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),Z4981,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1858,Z5639,Z1858,Z1858⟩,⟨Z2738,(R Z6712 u64 64),Z2738,Z2738⟩⟩,⟨⟨Z194,Z4103,Z194,Z194⟩,⟨(R u93 Z1287 93),(R Z5225 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z5756,Z2156,Z2156⟩,⟨Z2916,Z6989,Z2916,Z2916⟩⟩,⟨⟨Z518,Z4406,Z518,Z518⟩,⟨Z1445,(R Z5424 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z6056 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),(R Z7502 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4606,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5535 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6452 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R (R Z7672 u64 64) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7847 u64 64),(R u1 Z42 1)⟩,⟨Z1117,(R Z5005 u106 106),Z1117,Z1117⟩,⟨Z1936,Z5668,Z1936,Z1936⟩,⟨(R Z2784 u126 126),Z6809,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4206 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,(R (R Z5245 u79 79) u126 126),Z1336,Z1336⟩,⟨Z2218,(R Z5796 u106 106),Z2218,Z2218⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7117 u64 64) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4475,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u126 126),(R Z7539 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4694,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5567 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R Z7697 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z5027 u126 126),Z1161,Z1161⟩,⟨(R Z1974 u104 104),(R Z5703 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R Z6840 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u8 Z366 8),(R Z4236 u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1375,(R Z5264 u79 79),Z1375,Z1375⟩,⟨Z2240,(R Z5839 u106 106),Z2240,Z2240⟩,⟨(R Z3047 u124 124),(R Z7176 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4527 u106 106),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),(R Z5474 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6260,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3395,Z7586,Z3395,Z3395⟩⟩,⟨⟨Z953,(R Z4924 u79 79),Z953,Z953⟩,⟨(R u103 Z1810 103),Z5589,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3661,Z7734,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z5056 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2045 8),(R Z5733 u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2850,Z6863,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z452 65),Z4331,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R (R Z5292 u79 79) u106 106),Z1411,Z1411⟩,⟨(R u60 Z2261 60),Z5976,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7340 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z607,Z4567,Z607,Z607⟩,⟨(R u29 Z1568 29),(R Z5508 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6388,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3500,(R (R Z7644 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z1019 84),Z4960,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u60 Z2639 60),Z6644,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3726,(R Z7769 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7808 u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4987,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),(R Z5648 u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2754,Z6741,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),(R Z4113 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R Z5230 u79 79),Z1304,Z1304⟩,⟨Z2160,(R Z5770 u106 106),Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z7034,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4432,Z531,Z531⟩,⟨(R u84 Z1453 84),Z5430,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),(R Z6072 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3244,(R Z7506 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R u16 Z783 16),(R Z4615 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5540 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6468 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R Z7680 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R Z5010 u126 126),Z1127,Z1127⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨Z2789,(R Z6820 u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u103 Z345 103),(R Z4212 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,(R Z5249 u79 79),Z1349,Z1349⟩,⟨Z2222,(R Z5801 u106 106),Z2222,Z2222⟩,⟨(R u60 Z3004 60),Z7135,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z565,Z4495,Z565,Z565⟩,⟨(R u93 Z1489 93),(R Z5457 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6180,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,(R Z7543 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z905 u20 20),(R Z4703 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1762 u106 106),Z5572,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2555 113),(R Z6532 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,(R Z7707 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R Z5038 u106 106),Z1171,Z1171⟩,⟨(R u103 Z2022 103),(R Z5710 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),(R Z6847 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4247 u79 79) u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1390,(R (R Z5270 u79 79) u106 106),Z1390,Z1390⟩,⟨Z2244,(R (R Z5852 u106 106) u126 126),Z2244,Z2244⟩,⟨Z3051,(R Z7235 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z582 16),Z4536,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1531 93),(R Z5489 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6276,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R Z7605 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z960 u20 20),(R Z4928 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,(R Z5596 u126 126),Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R Z7741 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z150,Z4078,Z150,Z150⟩,⟨(R u8 Z1209 8),(R Z5211 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2049 8),Z5738,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨(R Z481 u14 14),Z4352,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1416,(R (R Z5297 u79 79) u106 106),Z1416,Z1416⟩,⟨Z2275,Z5992,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7346,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z614 u80 80),Z4575,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1583 93),Z5516,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R Z6404 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,(R (R Z7652 u88 88) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1029 84),Z4965,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1835,(R Z5618 u106 106),Z1835,Z1835⟩,⟨(R u84 Z2664 84),Z6660,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3738,(R Z7773 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R Z7813 u104 104),(R u65 Z31 65)⟩,⟨Z1095,(R Z4995 u106 106),Z1095,Z1095⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨Z2764,(R Z6756 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z250 8),Z4119,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1316,(R Z5235 u79 79),Z1316,Z1316⟩,⟨Z2197,(R Z5777 u126 126),Z2197,Z2197⟩,⟨(R u60 Z2958 60),(R Z7083 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z542,Z4450,Z542,Z542⟩,⟨(R u29 Z1469 29),(R Z5436 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6108,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,(R Z7510 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),(R Z4656 u106 106),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5545,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6484 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7685 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5016,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R Z5689 u106 106),Z1950,Z1950⟩,⟨Z2809,(R Z6825 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4219 u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1356,(R Z5254 u79 79),Z1356,Z1356⟩,⟨Z2229,Z5806,Z2229,Z2229⟩,⟨Z3018,(R Z7147 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z569,Z4510,Z569,Z569⟩,⟨(R u93 Z1495 93),(R Z5462 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6200,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3333,(R Z7565 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z921 84),(R Z4714 u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1788 u39 39),Z5577,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z6548,Z2574,Z2574⟩,⟨Z3644,Z7715,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z5043,Z1190,Z1190⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5715 u126 126),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6853,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u8 Z376 8),(R Z4252 u79 79),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1401,(R (R Z5275 u79 79) u126 126),Z1401,Z1401⟩,⟨(R u60 Z2250 60),(R Z5858 u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),Z7290,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z593,(R Z4547 u126 126),Z593,Z593⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),(R Z6292 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,Z7616,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z969 84),(R Z4933 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1823,(R Z5601 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R Z6612 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,(R Z7745 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4083,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1216,(R Z5216 u79 79),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z5743,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R Z6883 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z488,(R Z4363 u126 126),Z488,Z488⟩,⟨(R u60 Z1426 60),(R Z5302 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6008,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3179 u64 64),(R Z7362 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4587,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z6420 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R (R Z7660 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4970,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1839,(R Z5623 u126 126),Z1839,Z1839⟩,⟨(R Z2675 u124 124),Z6676,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3759,(R Z7781 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R Z7800 u104 104),(R u65 Z20 65)⟩,⟨Z1042,Z4978,Z1042,Z1042⟩,⟨Z1852,(R (R Z5636 u106 106) u126 126),Z1852,Z1852⟩,⟨Z2731,(R Z6700 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z183 84),Z4099,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1255 29),(R Z5222 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u106 106),(R Z5752 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6980 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z502 78),Z4378,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u84 Z1441 84),(R Z5309 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),(R Z6028 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z7489 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4602,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5530 u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R (R Z7665 u88 88) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7830,(R u1 Z38 1)⟩,⟨Z1111,Z5001,Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5665 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R Z6794 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z291 78),(R Z4200 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1329,(R Z5241 u79 79),Z1329,Z1329⟩,⟨Z2211,(R Z5784 u126 126),Z2211,Z2211⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7111 u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4463 u126 126),Z558,Z558⟩,⟨(R u29 Z1475 29),Z5444,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6136,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7524,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4675,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5553,Z1733,Z1733⟩,⟨(R u49 Z2532 49),(R Z6504 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,Z7690,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z5023,Z1154,Z1154⟩,⟨Z1969,Z5698,Z1969,Z1969⟩,⟨(R u103 Z2816 103),Z6836,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4231 u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1368,(R (R Z5261 u79 79) u106 106),Z1368,Z1368⟩,⟨Z2237,Z5813,Z2237,Z2237⟩,⟨Z3044,Z7164,Z3044,Z3044⟩⟩,⟨⟨Z574,Z4518,Z574,Z574⟩,⟨(R u29 Z1504 29),Z5469,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6248 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R (R Z7577 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z927,(R Z4731 u126 126),Z927,Z927⟩,⟨Z1799,(R Z5586 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3654,Z7730,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z5050,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2042,Z5721,Z2042,Z2042⟩,⟨Z2844,(R Z6860 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R Z5281 u79 79),Z1408,Z1408⟩,⟨(R u60 Z2256 60),(R Z5871 u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7323,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z601,Z4556,Z601,Z601⟩,⟨(R u29 Z1565 29),Z5502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),Z6376,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,(R Z7641 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z988,Z4955,Z988,Z988⟩,⟨Z1828,Z5607,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6632,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3718,Z7750,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7804 u104 104),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R Z4984 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,Z5642,Z1859,Z1859⟩,⟨Z2748,Z6720,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5226 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z5757,Z2157,Z2157⟩,⟨(R u113 Z2921 113),(R Z7011 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,(R Z4414 u126 126),Z519,Z519⟩,⟨(R u84 Z1447 84),Z5425,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2305 45),Z6060,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z7503 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4607,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5536,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6456 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z7675 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z7849,(R u1 Z43 1)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨Z1937,(R Z5670 u126 126),Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z6810 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z300,(R Z4207 u79 79),Z300,Z300⟩,⟨Z1344,(R Z5246 u79 79),Z1344,Z1344⟩,⟨Z2219,(R Z5797 u106 106),Z2219,Z2219⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7125,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4476,Z562,Z562⟩,⟨(R u93 Z1485 93),Z5450,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6160,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7540 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4695,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R Z5568 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7702,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5028,Z1167,Z1167⟩,⟨Z1975,Z5704,Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z6841,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4239 u79 79),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1380,(R (R Z5266 u79 79) u126 126),Z1380,Z1380⟩,⟨Z2241,(R (R Z5845 u106 106) u126 126),Z2241,Z2241⟩,⟨(R Z3048 u124 124),(R Z7203 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4531,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6264 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3413,(R Z7589 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z957 u20 20),(R Z4925 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1811,(R Z5591 u106 106),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6584,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3671,Z7735,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z5208 u79 79),Z1200,Z1200⟩,⟨(R u8 Z2046 8),(R Z5734 u106 106),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,Z6866,Z2852,Z2852⟩⟩,⟨⟨(R Z455 u77 77),Z4334,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R (R Z5293 u79 79) u106 106),Z1412,Z1412⟩,⟨(R u60 Z2262 60),Z5980,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7341 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z611,Z4568,Z611,Z611⟩,⟨(R u29 Z1569 29),Z5510,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R Z7645 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z1023 84),Z4961,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1832,Z5613,Z1832,Z1832⟩,⟨(R u60 Z2645 60),Z6648,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3733,(R Z7770 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7809 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z4990,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),Z5649,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2755,Z6745,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),(R Z4114 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z5231 u79 79),Z1307,Z1307⟩,⟨Z2161,(R (R Z5772 u106 106) u126 126),Z2161,Z2161⟩,⟨(R u113 Z2939 113),(R Z7035 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z534,Z4435,Z534,Z534⟩,⟨(R u84 Z1456 84),Z5432,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,(R Z7507 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z784 16),Z4619,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5541,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6472 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,(R (R Z7681 u64 64) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,Z5011,Z1131,Z1131⟩,⟨Z1947,Z5676,Z1947,Z1947⟩,⟨Z2792,(R (R Z6821 u88 88) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4214 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1353,(R (R Z5251 u79 79) u106 106),Z1353,Z1353⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨(R u60 Z3005 60),(R Z7137 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4496,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6184,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z7544 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z906 u20 20),(R Z4704 u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u106 106),Z5573,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R Z7709 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z5040 u106 106) u126 126),Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z5711,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),(R Z6848 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4248 u79 79) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1394,(R Z5271 u79 79),Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z5853,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),(R Z7240 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4538,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5490 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6280,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3460,(R Z7607 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z962,(R (R Z4930 u79 79) u106 106),Z962,Z962⟩,⟨Z1820,Z5597,Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,(R Z7742 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4079,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1210,(R Z5212 u79 79),Z1210,Z1210⟩,⟨(R u8 Z2050 8),Z5739,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2864 u64 64),(R Z6877 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z483,Z4354,Z483,Z483⟩,⟨(R u60 Z1417 60),(R Z5298 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2277,Z5996,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7350,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),Z4576,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5519 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6408,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7653 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z1030 84),Z4967,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1836,Z5619,Z1836,Z1836⟩,⟨(R u84 Z2667 84),Z6664,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3739,(R Z7774 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7815 u104 104),(R u65 Z32 65)⟩,⟨Z1096,Z4996,Z1096,Z1096⟩,⟨(R Z1894 u39 39),Z5658,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2770,(R Z6763 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z263 8),(R Z4194 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1321,(R Z5236 u79 79),Z1321,Z1321⟩,⟨Z2198,Z5778,Z2198,Z2198⟩,⟨(R u60 Z2959 60),(R Z7087 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3298,(R (R Z7511 u64 64) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4659 u106 106),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6488 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R (R Z7686 u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5017,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R (R Z5691 u106 106) u126 126),Z1957,Z1957⟩,⟨(R Z2810 u39 39),(R Z6826 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4220 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1357,(R (R Z5256 u79 79) u126 126),Z1357,Z1357⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z3037,(R Z7149 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z570 16),Z4512,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨Z3335,(R Z7567 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z922 84),(R Z4715 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R Z5579 u126 126),Z1789,Z1789⟩,⟨Z2575,Z6552,Z2575,Z2575⟩,⟨Z3647,Z7716,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z5045 u126 126),Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),Z5716,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2835,(R Z6856 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1402,(R Z5276 u79 79),Z1402,Z1402⟩,⟨(R u60 Z2252 60),Z5859,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3061 60),(R Z7291 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4550,Z594,Z594⟩,⟨(R u29 Z1555 29),Z5495,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z6352,Z2467,Z2467⟩,⟨Z3488,Z7630,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4935 u79 79) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,(R Z7746 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z176,Z4084,Z176,Z176⟩,⟨(R u8 Z1217 8),(R Z5217 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2089 45),(R Z5745 u126 126),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2871,(R Z6947 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z491 78),Z4366,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1429 60),(R Z5303 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6012,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7372 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4588,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u16 Z1620 16),Z5523,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3538,(R (R Z7661 u88 88) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4972 u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1840,Z5624,Z1840,Z1840⟩,⟨Z2681,Z6680,Z2681,Z2681⟩,⟨Z3760,(R Z7795 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30608 ok30608)
