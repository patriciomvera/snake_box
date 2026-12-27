import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s39206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 7674584203072756809742) (lf 57349)) (node (lf 3020251173) (lf 900827140743299136) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906181) (lf 8265060173910305767468) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 1130531060825522212) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 3309935) (lf 8707745990788493377558) (lf 13490004101)) (node (lf 64325255864357) (lf 1008892084880637968) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256791060496) (lf 7527136373262611120182) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2089199) (lf 140754334285892) (lf 2089199) (lf 2089199))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 8707908128071660404772) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 1144052852273938448) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 1130511267736879112) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 5460866824533992112136) (lf 7986913369) (lf 7986913369))) (node (node (lf 15033958556) (lf 963864889196724268) (lf 1107999865461932102) (lf 15033958556)) (node (lf 12819292335) (lf 819754091852234782) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1044920335231418382) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 8560262102494514708488) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3408201) (lf 140747018387470) (lf 1335435)) (node (lf 1062944631225090188) (lf 918844280247222339) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 7379517380278345973806) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 936839992360697894) (lf 1908967) (lf 1908967))) (node (node (lf 42334217805837) (lf 3539325) (lf 1153056754604359702) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 819749693805658128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 9371954895824997842998) (lf 1728659) (lf 1728659)) (node (lf 17248919761) (lf 17181139014) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832447049751) (lf 1144021518205829148) (lf 1153035864956862502) (lf 47832447049751)) (node (lf 1548459) (lf 9371720694350722990108) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 5534689829625983565832) (lf 2089211) (lf 2089211))) (node (node (lf 12148121765) (lf 918841538044854318) (lf 9002983999846767853648) (lf 12148121765)) (node (lf 1614019) (lf 918839882200645662) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 1130494775867523092) (lf 15101272273) (lf 15101272273)) (node (lf 3424537) (lf 6789077436038792790028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 131403384971431) (lf 1008918477656555596) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 9298077843139431333934) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429645) (lf 101165472202808) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 95668450738192) (lf 8781478931584518651940) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 864790088797028368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482309) (lf 9298077857433082495048) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 1130531064315183192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972860937) (lf 109962102112286) (lf 9002947957855609290808) (lf 5972860937)) (node (lf 4362575901) (lf 7379562406379015110684) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 137998105100300) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 7674584199774221926408) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503581351) (lf 918833290969448500) (lf 1153055659521900632) (lf 15503581351)) (node (lf 56630687899719) (lf 1135030259721961502) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 1130538756333289492) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9076626823570268815372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 9076861015148939018260) (lf 2617368583)) (node (lf 167128854790160) (lf 1135030259721961539) (lf 167128854790160) (lf 167128854790160)) (node (lf 16040730767) (lf 7527172400960118521908) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590605) (lf 138001863196740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 123151745310736) (lf 1098968476817080356) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 963875879145439248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1130534364192292972) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020038606860) (lf 139646432993310) (lf 8707800059272789360708) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 864785690750451742) (lf 16980091053) (lf 16980091053)) (node (lf 1810589) (lf 140747891376140) (lf 1810589) (lf 1810589)) (node (lf 141304358772929) (lf 8707745983091911983112) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15637880969) (lf 918834390481076278) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964745) (lf 7379517379178834346028) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 1153040261258608652) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 8781388847497343172622) (lf 90119)) (node (lf 7315234853) (lf 918841539252813888) (lf 7315234853) (lf 7315234853)) (node (lf 119311039013001) (lf 9298122878036193493036) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 1130534359360454692) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3375481) (lf 1107967979624644630) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 95660598870032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712333) (lf 7896107283534492270646) (lf 1712333) (lf 1712333)) (node (lf 16040943791) (lf 118755510911046) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 900805692213452828) (lf 1153049058962374692) (lf 99516339626117)) (node (lf 516157) (lf 963856087935860764) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1130517864806744072) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 630578719320277000) (lf 7986683961) (lf 7986683961))) (node (node (lf 319523) (lf 1135001675037114412) (lf 1071975465952673862) (lf 319523)) (node (lf 1581121) (lf 963869282075574302) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1130534357884059662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227913) (lf 1153049057083326472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 1153035863346249742) (lf 7158066364012550996100)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1044926383417786406) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093899) (lf 3441023) (lf 7674593222366639472676) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 963864884028997648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 8265042170506912530496) (lf 14564352197) (lf 14564352197)) (node (lf 130857723298000) (lf 1130522267685158992) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117657878806662) (lf 95668450738206) (lf 882806686732550200) (lf 117657878806662)) (node (lf 1564843) (lf 8264925057125391384604) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 698139315498287116) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 7674512142180183867400) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369412773) (lf 1008913530592428078) (lf 1153049061915164752) (lf 15369412773)) (node (lf 11953940561512800755778) (lf 918844280247222302) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 843877) (lf 1130511268542185492) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 6789140486433576091660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 1153022669609173012) (lf 10000375941)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 9371909855430677545006) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484331) (lf 1130531062167699512) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961448974183116652550) (lf 100066497314832) (lf 882795691616272420) (lf 9961448974183116652550)) (node (lf 105015777091735) (lf 1008905279020367888) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679371776148) (lf 9371909869724328706120) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549875) (lf 1130537661385048152) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056277933637652) (lf 112155286855710) (lf 1153040264211398712) (lf 1261056277933637652)) (node (lf 8389107765) (lf 7896107269240841109532) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130522263121756172) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1153012773199069192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875364007) (lf 963877534721294388) (lf 1153056760107286632) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 6715398563727063498796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 747682760361295894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 936825693676290060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 738672806958759958) (lf 4765048839)) (node (lf 3691421747) (lf 1144037463741677664) (lf 3691421747) (lf 3691421747)) (node (lf 122059750981774) (lf 9371846808334429126708) (lf 122059750981774) (lf 122059750981774)) (node (lf 9298226494919463764140) (lf 1130522266879852612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 138551552344080) (lf 8560226089090658467876) (lf 1543675923)) (node (lf 1515577) (lf 1008916274136809488) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 698136016694919176) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805995245751) (lf 1130538762238869612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14832345229) (lf 810742501865848876) (lf 1153035866970128452) (lf 14832345229)) (node (lf 4362592303) (lf 1008900880973791262) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 698140415144149006) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 1044909887320539144) (lf 17248821441) (lf 17248821441))) (node (node (lf 1044936279761125512) (lf 963877534855512118) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120437257) (lf 9371765739143089799212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 747687708499165220) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 6051198666989325418510) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7674593210272011567118) (lf 1204357)) (node (lf 95119232770189) (lf 1008911876090257472) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211803272) (lf 9372080991117006307372) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15638257831) (lf 1130538757407031332) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3187075) (lf 9076734915458884042774) (lf 13624500363)) (node (lf 99517816152213) (lf 109955994861584) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7896125297933001785398) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 129752774836294) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237015) (lf 963859940924637212) (lf 1153022670817132582) (lf 1237015)) (node (lf 516147) (lf 6420241642551826022428) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 1130531058946473992) (lf 15101272279) (lf 15101272279)) (node (lf 7047159865) (lf 1152998479547695112) (lf 7047159865) (lf 7047159865))) (node (node (lf 1400995) (lf 810743601377476654) (lf 1099005860212703302) (lf 1400995)) (node (lf 12953559225) (lf 864791188308672542) (lf 12953559225) (lf 12953559225)) (node (lf 15101321433) (lf 140747891392526) (lf 15101321433) (lf 15101321433)) (node (lf 3293453) (lf 1153055654153191432) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 9076861011850404134926) (lf 2483101701)) (node (lf 3154436111) (lf 1135017065582231619) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 9371810776238875213870) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 85766403489808) (lf 9076545771971115532324) (lf 112711552835717)) (node (lf 65424767508519) (lf 810743593928343568) (lf 65424767508519) (lf 65424767508519)) (node (lf 14161584277) (lf 9298077853035035983936) (lf 14161584277) (lf 14161584277)) (node (lf 1990771) (lf 1130533262801600592) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 98960543219742) (lf 1153029269094957112) (lf 963870385950048390)) (node (lf 1466523) (lf 7379508363183486566428) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130493675819008012) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 6051207670890045292552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 1144009973803499566) (lf 1153052360450097232) (lf 1368103)) (node (lf 11953940561512599404548) (lf 1144024264971190302) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 1130522263658627092) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 8560027917512914272268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 972858889278636052) (lf 13221666949)) (node (lf 1071961176664260750) (lf 1144026468625399884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 7084369478396991160372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 109955994902544) (lf 9002893903664964468772) (lf 95667109314694)) (node (lf 135802102669463) (lf 900819985864507408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854576788) (lf 8265105227498765598796) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443547829) (lf 1062977065811017832) (lf 16443547829) (lf 16443547829))) (node (node (lf 253979) (lf 117660831105054) (lf 936856480001867844) (lf 253979)) (node (lf 12953559221) (lf 7896125283639350624284) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1062934733606715404) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 7969822176946659196936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11208532105) (lf 1135006073083625524) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1130511268676403222) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 7969930265536739541004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 9002749780780306956310) (lf 10134610055)) (node (lf 16308936883) (lf 85763920461840) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528078) (lf 9371864822732938641460) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503584176538450182190) (lf 1130533261996294212) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 89620666892316) (lf 9076734923155465437220) (lf 14161191059)) (node (lf 4362543159) (lf 1008918473160097808) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568621101266) (lf 1130485978969063432) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 135805189939383) (lf 1108016360619688046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960965571011592206) (lf 878301994438541356) (lf 1153049061109858372) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 819750793317302302) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130504671069667342) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 1107960283043250184) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 1135007172595253302) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 882795697320525860) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 6124994650483552600078) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1153029266276384782) (lf 1204359)) (node (lf 130303739076749) (lf 1135014321366990912) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 7896017207143898185774) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1108016365787996326) (lf 882796796832153638) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42334217674763) (lf 3416479) (lf 1153049058022850582) (lf 42334217674763)) (node (lf 101716973625493) (lf 138546786844688) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 8265105215404137693238) (lf 5839151123) (lf 5839151123)) (node (lf 16040927441) (lf 134150821412934) (lf 16040927441) (lf 16040927441))) (node (node (lf 5838725143) (lf 1134996726765027356) (lf 972868784883286054) (lf 5838725143)) (node (lf 417819) (lf 7527046286976412385308) (lf 417819) (lf 417819)) (node (lf 123159866687688) (lf 1130534357481406472) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693417238545760312) (lf 7674485120582419595272) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10773132750418740527108) (lf 864786790463569966) (lf 140753863868486) (lf 10773132750418740527108)) (node (lf 565315) (lf 1008906378532012062) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 738675560972320788) (lf 15101305049) (lf 15101305049)) (node (lf 3457297) (lf 6789041407241773760524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 7969669061156398088212) (lf 4630618117)) (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 9298059828740921819182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 13086474256) (lf 7674674287159932289060) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 1008901980485435408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836757) (lf 9298167925027583557696) (lf 14832836757) (lf 14832836757)) (node (lf 16443662515) (lf 1130538760359821392) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 107214597963806) (lf 140749836959800) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 7379517370382741323804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1130504670935449612) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 7969669054559328321544) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10847144912192639614982) (lf 864790095440904244) (lf 9076843038133824847960) (lf 10847144912192639614982)) (node (lf 13490495621) (lf 1144026463994478622) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 1071941933398343700) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 7969822179145682452492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 8560226080294565445652) (lf 1543577607)) (node (lf 3154485265) (lf 1135024766928781398) (lf 3154485265) (lf 3154485265)) (node (lf 8707854109071898083468) (lf 9371765743541136310324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 140749837656120) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973577) (lf 112163272884240) (lf 972867685371658276) (lf 1140973577)) (node (lf 135802505322647) (lf 1135007169977434128) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 9371954907919625748556) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800679) (lf 1099005862830047336) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 138549404860446) (lf 1071964470836248644) (lf 1286173)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1098963530625744908) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 882780298453483528) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15637733513) (lf 864791194952532022) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 7527082324569524437036) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 8560262104693537964044) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3162479) (lf 7674674279463350894614) (lf 1122313)) (node (lf 8929043885775664726162) (lf 864776894657298448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 9298167918430513791028) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1130537660042870852) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 8781623046772594769956) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1135024762163740688) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568621101206) (lf 1130494775062216712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1112522164304265398) (lf 140753864188020) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15101075613) (lf 900814488306475052) (lf 972891874627551302) (lf 15101075613)) (node (lf 8523341855) (lf 963865983540641822) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 137998239318030) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 8707800026287440527368) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 1144014369366499382) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 8265042159511796252716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 936838892849070116) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 6125057700878335901710) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 7969732108252646506510) (lf 90117)) (node (lf 7315234859) (lf 918839882200645667) (lf 7315234859) (lf 7315234859)) (node (lf 119310502109321) (lf 9298077842039919706156) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1062939682415673380) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3342703) (lf 1153029266813255702) (lf 109960357789828)) (node (lf 64325255864341) (lf 1134992876326060048) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791027728) (lf 7896071254737473241142) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718383) (lf 114359611818054) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 878301993364799516) (lf 8781695104366632828964) (lf 99516339626131)) (node (lf 12953526455) (lf 774704900767727644) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 85221278531592) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 6051162634893771505672) (lf 7986913337) (lf 7986913337))) (node (node (lf 1835200) (lf 963864884029186092) (lf 140751447654470) (lf 1835200)) (node (lf 17114325175) (lf 864790088797028382) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8707836055084459556872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3424585) (lf 7969930266636251168782) (lf 1597579)) (node (lf 1062952877763674252) (lf 918844288233209928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 7896026214343152943150) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 1130517866820010022) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 6789149506826970382372) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 864785690750451728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 9372080996614564446262) (lf 16309215443) (lf 16309215443)) (node (lf 17248886993) (lf 17181925446) (lf 17248886993) (lf 17248886993))) (node (node (lf 118209782145171) (lf 94568939094046) (lf 1153040263003439142) (lf 118209782145171)) (node (lf 1548443) (lf 6641611578635998052380) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 140747891343368) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 6051198663690790535176) (lf 2056435) (lf 2056435))) (node (node (lf 11611185285) (lf 963865983540641827) (lf 9076770976141740277840) (lf 11611185285)) (node (lf 1663171) (lf 963875879145439262) (lf 1663171) (lf 1663171)) (node (lf 17248821465) (lf 828747553519894548) (lf 17248821465) (lf 17248821465)) (node (lf 3490073) (lf 7231799293808627335180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 1153012774004375572) (lf 10000343173)) (node (lf 131403384971407) (lf 1008918473160097859) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 9371864819434403758126) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 138001057890360) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 17043571204103) (lf 107214061027344) (lf 9002839860469435924516) (lf 17043571204103)) (node (lf 101717107957927) (lf 900818886352863248) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832672917) (lf 9371864833728054919240) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 1062968269717995608) (lf 2007157) (lf 2007157))) (node (node (lf 5973155861) (lf 109955995164702) (lf 9076734934150581715000) (lf 5973155861)) (node (lf 8389140541) (lf 7527136358968959959068) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 936833944040112140) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 8781388844198808289288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282290311) (lf 918841538447507508) (lf 1153056759033544792) (lf 12282290311)) (node (lf 47833655336967) (lf 1144037459110920222) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990851) (lf 140747891441684) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 882782497476739084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 1153055654958497812) (lf 4764852231)) (node (lf 167130062766096) (lf 1135030264486920288) (lf 167130062766096) (lf 167130062766096)) (node (lf 16040681615) (lf 7896107282434980642868) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 936856485035114564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957261) (lf 123158389325840) (lf 1107975676206039076) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1144019866924613648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 9372081019704308629600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975031351) (lf 1099008061853302892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663780156267462668) (lf 139651063988254) (lf 8781587035567761784900) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 900814488306286622) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 140754333827084) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1153029265873731592) (lf 17249050849) (lf 17249050849))) (node (node (lf 101166211170440) (lf 918841538581725238) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 7527091331768779194412) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130538756467507222) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 9003056020057410568204) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 9002749776382260445198) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 963875879145439267) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 9371909854331165917228) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1098968479434702884) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3408249) (lf 140747555258390) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 98959536406544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 8265042165009354391606) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 138003205521478) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312389) (lf 900827138327379996) (lf 9076861023945032040484) (lf 10537312389)) (node (lf 499763) (lf 1008892084880654364) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 972862740790706184) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 7674476113383164837896) (lf 7852597337) (lf 7852597337))) (node (node (lf 417827) (lf 1135014320024813612) (lf 1098997064119550022) (lf 417827)) (node (lf 1441187619047702584) (lf 1008905279020367902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1098963530759962638) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 9076861008551869251592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3457357) (lf 8560262105793049591822) (lf 1089541)) (node (lf 3154468903) (lf 1008916274136809539) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162635) (lf 7379562416274619760686) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908937) (lf 1130531060959739942) (lf 1908937) (lf 1908937))) (node (node (lf 112711552835723) (lf 3506559) (lf 7969741127546529169444) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1008900880973791248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449555) (lf 9298059838636526469184) (lf 16443449555) (lf 16443449555)) (node (lf 140753462198480) (lf 1044949473161969744) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117659959222418) (lf 95662008287262) (lf 7674728341350577111096) (lf 117659959222418)) (node (lf 1564827) (lf 9297942725255005323292) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 7969660047360073564168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499013) (lf 1135002774548742190) (lf 8781713142954398154832) (lf 99517413499013)) (node (lf 11953832472922519257092) (lf 963880277192015902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 876645) (lf 85222083837972) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 738667309400621068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 9002893894868871446548) (lf 11074117765)) (node (lf 855780147877691534) (lf 1135019269370642508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323533) (lf 9298167915131978907694) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1062950677531951160) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961448981879765196806) (lf 100060054863888) (lf 7674728330355460833316) (lf 9961448981879765196806)) (node (lf 135802505339063) (lf 1135006070465789968) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269854691476) (lf 9298167929425630068808) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662517) (lf 1130538760896692312) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056277933637640) (lf 112163272884254) (lf 9076861034940148318264) (lf 1261056277933637640)) (node (lf 4094009373) (lf 8265042150715703230492) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1044912086343442444) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953199) (lf 7231952413996934955016) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338427527) (lf 1008905283517022260) (lf 9076870070726705397868) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 7379481350381815316524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 972854491232124940) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 7674584207470803320854) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1144052854756982908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855844003982) (lf 7896125296833490157620) (lf 130855844003982) (lf 130855844003982)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 139648916504592) (lf 8707800041680603316260) (lf 5570207763)) (node (lf 35737953558581) (lf 1135017065582231568) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 698139315229851656) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310323415) (lf 140754334613612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 121506572181645) (lf 810742495423397932) (lf 8560262135479863541828) (lf 121506572181645)) (node (lf 4362592287) (lf 1135001672419213342) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 738675560569667598) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124213952) (lf 1062924286098456584) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127555698213000) (lf 1008906383028650038) (lf 127555698213000) (lf 127555698213000)) (node (lf 57730333745221) (lf 7379562415175108132908) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 7674512145478718750734) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1153012773601722382) (lf 1335429)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249731208) (lf 6715425586424339398702) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577847527) (lf 140748495478820) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1153035863883120662) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 112155286552592) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 8265060179407863906358) (lf 14027432137) (lf 14027432137)) (node (lf 17248936173) (lf 138004547862598) (lf 17248936173) (lf 17248936173))) (node (node (lf 2080563219) (lf 963856087936163868) (lf 882796791127900198) (lf 2080563219)) (node (lf 516123) (lf 6641602571436743295004) (lf 516123) (lf 516123)) (node (lf 14564384969) (lf 1062934733338279944) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862825528) (lf 6789041405042750504968) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1466531) (lf 878300895061114926) (lf 140753058463814) (lf 1466531)) (node (lf 17248559293) (lf 900819985864507422) (lf 17248559293) (lf 17248559293)) (node (lf 15101321425) (lf 140754333843470) (lf 15101321425) (lf 15101321425)) (node (lf 3211535) (lf 1153056753664835592) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 6789077440436839301140) (lf 4630585349)) (node (lf 7449468967) (lf 1135017070347386952) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 7527172397661583638574) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 107212852920336) (lf 1153012775078117412) (lf 112711552966797)) (node (lf 65424767508503) (lf 900815587817930768) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443400341) (lf 9371864829330008408128) (lf 16443400341) (lf 16443400341)) (node (lf 7986913395) (lf 1071971070926241872) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 107214463729694) (lf 936849882932101176) (lf 1543675913)) (node (lf 2056371) (lf 7896017197248293535772) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 747682759690207244) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 6789077433839769534472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10846928735012479320070) (lf 1144009971319988270) (lf 1153055658985029712) (lf 10846928735012479320070)) (node (lf 13758963909) (lf 963882476215304222) (lf 13758963909) (lf 13758963909)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1153011673955860492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 1044916484390305812) (lf 13221798021)) (node (lf 1071961176664227982) (lf 1008923970718318659) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 7379517383576880857140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1098979474550980664) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 109964249595920) (lf 9076680879959936892964) (lf 9346855575561)) (node (lf 100617327796375) (lf 918834384642424848) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1130533264412213352) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 123156241842206) (lf 972885277557702724) (lf 1286299)) (node (lf 12953559213) (lf 9371864809538799108124) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1130533258238197772) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 8560117987306438590472) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637733541) (lf 1144013272338382900) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 9297942734051098345516) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 85222218055702) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 8560226075896518934540) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 1153011674626949142) (lf 11208351879)) (node (lf 12282388627) (lf 774704900767711248) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 8265105214304626065460) (lf 1712209) (lf 1712209)) (node (lf 1648378493627318318) (lf 1071964473856475204) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013723795) (lf 85766403506204) (lf 1153035864822644772) (lf 12013723795)) (node (lf 4362543159) (lf 1135019264605519888) (lf 4362543159) (lf 4362543159)) (node (lf 999917878962176150) (lf 738675560167014408) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1144050111280365782) (lf 1130538762373087342) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10551960982613777399830) (lf 864785697394393132) (lf 9076861041537218084932) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 864786790262095902) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 882790748645785614) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 140746615734280) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 1135007169977540662) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 9371810775139363586092) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 1130511269615927332) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 6789077437138304417806) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 936826793187917838) (lf 1335431)) (node (lf 130304812884109) (lf 1144019869408149568) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 8264952088618760306734) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3441021) (lf 9076861016248450646038) (lf 24740957921293)) (node (lf 134702591025317) (lf 139646432690192) (lf 134702591025317) (lf 134702591025317)) (node (lf 12470512451469747699730) (lf 9298122883533751631926) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248936145) (lf 138005084799046) (lf 17248936145) (lf 17248936145))) (node (node (lf 3691175943) (lf 1134992876326379548) (lf 140748629000230) (lf 3691175943)) (node (lf 94905178124558540946620442) (lf 7895981168451274506268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 7969633025762309292040) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927599370608674) (lf 878307492130979886) (lf 140753998102598) (lf 10773348927599370608674)) (node (lf 581699) (lf 1135007169977434142) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 738671711003901972) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 7674485122781442850828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 1153003977911222292) (lf 2483200005)) (node (lf 61026049810471) (lf 963882481382768716) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 9371846805035894243374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 94568939094032) (lf 7969822192339821985828) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 1135002771930857488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 9372081002112122585152) (lf 16443449541) (lf 16443449541)) (node (lf 16577880275) (lf 140751448268880) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877321) (lf 105564055535646) (lf 7969930289725995352120) (lf 5972877321)) (node (lf 1548349) (lf 7527091322972686172188) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 882790748511567884) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 8559964864919107715080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 1153049062452035672) (lf 88859811120685952352403462)) (node (lf 15369609413) (lf 1008923970718318622) (lf 15369609413) (lf 15369609413)) (node (lf 1892547) (lf 1130534358286712852) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8560117989505461846028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1153035863748902932) (lf 2617319431)) (node (lf 4362461201) (lf 1144031961552699459) (lf 4362461201) (lf 4362461201)) (node (lf 16040730827) (lf 7527136372163099492404) (lf 16040730827) (lf 16040730827)) (node (lf 16980484301) (lf 140749837393976) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361898505) (lf 117658683621392) (lf 1044925280483328036) (lf 44531361898505)) (node (lf 135801968320663) (lf 1144014369366392848) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 1130538761970434152) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020865789331144716) (lf 138546787147806) (lf 140750642266180) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 783720896249823262) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1130537656284774412) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002305) (lf 7674728314962298044424) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1062934734277804054) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 8707836057283482812428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899086345) (lf 3211631) (lf 7969822184643240591382) (lf 4899086345)) (node (lf 1482805) (lf 900805692213133328) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 9371954894725486215220) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 1107993270875504708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 878297595318222876) (lf 9002983975657512042532) (lf 1220629)) (node (lf 466997) (lf 1144031961552699408) (lf 466997) (lf 466997)) (node (lf 1108007568553951382) (lf 828747552714588168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050110474928310) (lf 140754334679156) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1573020) (lf 900827139401121836) (lf 1044949469739221062) (lf 1573020)) (node (lf 12953575607) (lf 1008901980485435422) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 936833944174329870) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 9002947931467330224136) (lf 3416479) (lf 3416479))) (node (node (lf 15772016811) (lf 1144021519950659638) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 9298059827641410191404) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 1130517866685792292) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 6789140487533087719438) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8560027918612425900046) (lf 286725)) (node (lf 59926403964965) (lf 918839888039215168) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 9371864818334892130348) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1130533259848810532) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3482023) (lf 936831191234428950) (lf 1006739467)) (node (lf 64324987297813) (lf 1144000075715018768) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9371810780636921724982) (lf 14027432137) (lf 14027432137)) (node (lf 1958063) (lf 138002668585030) (lf 1958063) (lf 1958063))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 9003056033251550101540) (lf 10537312403)) (node (lf 12953526453) (lf 819740897712521244) (lf 12953526453) (lf 12953526453)) (node (lf 5973401673) (lf 137997836664840) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 6789032397843495747592) (lf 7986815065) (lf 7986815065))) (node (node (lf 15033958556) (lf 1008900885470511148) (lf 1044953867785797702) (lf 15033958556)) (node (lf 17114325167) (lf 900818886352863262) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 1062934733740933134) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 1153040260990173192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3457353) (lf 8560226076996030562318) (lf 1335443)) (node (lf 8707709974640019669132) (lf 963880282359513160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 8264961095818015064110) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 972868789379727398) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 7231871364596804927524) (lf 81000834017446539126980612)) (node (lf 9002857885867424759956) (lf 900814488306286608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 7527172407557188288576) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362330144976) (lf 972891874627551259) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118209782145159) (lf 94562496643102) (lf 1153049059096592422) (lf 118209782145159)) (node (lf 2056381) (lf 7379481341585722294300) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 140754333794312) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 6789068426640514777096) (lf 2056427) (lf 2056427))) (node (node (lf 15369347237) (lf 1008901984982138926) (lf 1153040265822011472) (lf 15369347237)) (node (lf 1728707) (lf 1135012667535654942) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 1130504671472320532) (lf 17248821457) (lf 17248821457)) (node (lf 3522841) (lf 675616914617319436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 7674674278363839266836) (lf 11074084997)) (node (lf 105015105872015) (lf 1008918479804039244) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 8265105211006091182126) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 98966985670672) (lf 9076626836764408348708) (lf 25840603766799)) (node (lf 101717107957911) (lf 918833285130780688) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 8265105225299742343240) (lf 16443285653) (lf 16443285653)) (node (lf 8389566579) (lf 1071975468972752984) (lf 8389566579) (lf 8389566579))) (node (node (lf 5973155849) (lf 109964249595934) (lf 1153035866164822072) (lf 5973155849)) (node (lf 4094074925) (lf 9371810766343270563868) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130517865075179532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 747672309632122888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503646887) (lf 963869287243235380) (lf 9076861061328427384936) (lf 15503646887)) (node (lf 12027736550504451858498) (lf 1144052852273938462) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 140754333892628) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 167130062749712) (lf 1144037461594194016) (lf 167130062749712) (lf 167130062749712)) (node (lf 16040845455) (lf 8265042163909842763828) (lf 16040845455) (lf 16040845455)) (node (lf 130307497500845) (lf 1130517868833275972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435957257) (lf 138549404860432) (lf 140748494782500) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 918844280247222288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 698134917183275016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421719) (lf 1130537662727225452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537312397) (lf 783720904101576748) (lf 9002947964452679057476) (lf 10537312397)) (node (lf 1564735) (lf 918828887084204062) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 698139315632504846) (lf 14832738461) (lf 14832738461)) (node (lf 17249050817) (lf 936823494653034504) (lf 17249050817) (lf 17249050817))) (node (node (lf 127555698213028) (lf 963870381587218467) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852101) (lf 7896026213243641315372) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 140747891458070) (lf 15638241477) (lf 15638241477)) (node (lf 3473717) (lf 9076861010750892507148) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 9076536752677232869390) (lf 1106053)) (node (lf 59926403915789) (lf 963875884313002048) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 9298167914032467279916) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 1130537657895387172) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3424633) (lf 7969930271034297679894) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 100059182252048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712329) (lf 9298059833138968330294) (lf 1712329) (lf 1712329)) (node (lf 16040911023) (lf 127553751547974) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147990677) (lf 918820090991370268) (lf 1153055656032239652) (lf 12147990677)) (node (lf 499739) (lf 1134992876326076444) (lf 499739) (lf 499739)) (node (lf 794713) (lf 1130522262853320712) (lf 794713) (lf 794713)) (node (lf 7852597305) (lf 7969624018563054534664) (lf 7852597305) (lf 7852597305))) (node (node (lf 1351843) (lf 1144008874291871788) (lf 1108004263508508742) (lf 1351843)) (node (lf 12953575609) (lf 1135006070465789982) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457315920) (lf 1130537656418992142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 1153051256106614792) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3539277) (lf 1153040261392826382) (lf 872488965)) (node (lf 3154468879) (lf 1008916280780783688) (lf 3154468879) (lf 3154468879)) (node (lf 59928820162629) (lf 7896071250339426730030) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1062940781927301158) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3539327) (lf 8560036937906308562980) (lf 95118293049477)) (node (lf 1499191) (lf 1135001672419213328) (lf 1499191) (lf 1499191)) (node (lf 14564352149) (lf 9371846814931498893376) (lf 14564352149) (lf 14564352149)) (node (lf 140753462165712) (lf 1130531063778312272) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 963870385950048390) (lf 107214061027358) (lf 8707746009480191049784) (lf 963870385950048390)) (node (lf 2056383) (lf 9371729701549977747484) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 698140415009931276) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 8559955857719852957704) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 1135002771931029550) (lf 9076861048134287851600) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1008916274136809502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 137998641971220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7674584201973245181964) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 1153029266679037972) (lf 13221601413)) (node (lf 1071961176664260774) (lf 1144026466477916236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 9371954891426951331886) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 1130533261190987832) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222795) (lf 105564055535632) (lf 8560172045895129923620) (lf 11745222795)) (node (lf 101717107859607) (lf 1144013269854748688) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070428668052) (lf 9371954905720602493000) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549861) (lf 140751985139800) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261056277933621256) (lf 117658683621406) (lf 1153055657374416952) (lf 1261056277933621256)) (node (lf 8389107757) (lf 9298059818845317169180) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1044920335097200652) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106334) (lf 828737102924939272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 9076897092324469669996) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 7527055302971760164908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1130504671606538262) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1062926485121712140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 7969732112650693017622) (lf 10134560903)) (node (lf 12282405043) (lf 1144052852273938499) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159822) (lf 8265060178308352278580) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 1130531062973005892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 139646432993296) (lf 8781587017975575740452) (lf 10134659219)) (node (lf 3825655861) (lf 1144024264971190288) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1130484879457419272) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 1099009161364930670) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8117414155484147122316) (lf 878300894926897196) (lf 8707836088069808390212) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 1144008871808172062) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 747682759824424974) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 1071931485487415304) (lf 3162371) (lf 3162371))) (node (node (lf 127555698196616) (lf 1008906378532118582) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933166948361) (lf 7527136367765052981292) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 828752501791981604) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 1153002877996924942) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 7674674275065304383502) (lf 1597573)) (node (lf 130303739125901) (lf 1135012670153392192) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296242312) (lf 7084360467899201519662) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 140754334023716) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3375485) (lf 9076770944255903072278) (lf 1155085)) (node (lf 134702322573461) (lf 117653515780112) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 9298077847537477845046) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 130852286480454) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080563207) (lf 1008892084880957468) (lf 7674728331454972461094) (lf 2080563207)) (node (lf 1007679) (lf 7084324429206577840156) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 1130533257969762312) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862694456) (lf 7231763262812585050120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1108015258624950342) (lf 1351717)) (node (lf 17248559289) (lf 918834384642424862) (lf 17248559289) (lf 17248559289)) (node (lf 17248821471) (lf 698140415546802196) (lf 17248821471) (lf 17248821471)) (node (lf 3244303) (lf 5534662810227242549260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 675621312663830548) (lf 1409392645)) (node (lf 4228243471) (lf 1144024267454660680) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947140) (lf 7896107279136445759534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1098969578946330662) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 10938990608) (lf 7231952429390097743908) (lf 774704907278172292)) (node (lf 65424633258007) (lf 918829986595848208) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832836805) (lf 9298122889031309770816) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 1130534362313244752) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 100066497314846) (lf 972878680487936056) (lf 3825393685)) (node (lf 1400987) (lf 9371756723147742019612) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130494775330652172) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 675614715594063880) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10847144912193109418018) (lf 1144021519413788718) (lf 1153056758496673872) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 1008918473160097822) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 7231952416195958210572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3440993) (lf 140747421040660) (lf 1105927)) (node (lf 8781505959233624260750) (lf 1135024764781297750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 7896026217641687826484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 1130537659237564472) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 112161125400592) (lf 1153029267752779812) (lf 1140973581)) (node (lf 135801968418967) (lf 963870381587218448) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 9371909871923351961676) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 123151745310750) (lf 1044942872669372484) (lf 1269907)) (node (lf 12953559197) (lf 9298122869240100470812) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 1071941932861472780) (lf 1843421) (lf 1843421)) (node (lf 9408965512754617893054) (lf 9002839845076273135624) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416508041) (lf 1144013269854871604) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 9371729710346070769708) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 137998776188950) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 8707800028486463782924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 7231952421693516349462) (lf 11208417415)) (node (lf 16308953267) (lf 783712100156669968) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 9298122882434240004148) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740300070958) (lf 1130534361507938372) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 14161207443) (lf 107212852936732) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 466999) (lf 1144026463994478608) (lf 466999) (lf 466999)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 140754334629998) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960982613777399822) (lf 864785690951942188) (lf 1153051260133146692) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 900815587817930782) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1130511268139532302) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 7969930263337716285448) (lf 3293443) (lf 3293443))) (node (node (lf 11611234443) (lf 1135014320695902262) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 90170355925028) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 7674521152677973508110) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 972855590743752718) (lf 1597575)) (node (lf 846771849111306380) (lf 1144019866924638272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679563) (lf 9297969756748374245422) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 91269867552806) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 3473789) (lf 1153052356557783062) (lf 42333143965709)) (node (lf 134702591025301) (lf 783720896249823248) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761491) (lf 9371909859828724056118) (lf 1761491) (lf 1761491)) (node (lf 17248919785) (lf 135250333057094) (lf 17248919785) (lf 17248919785))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 8707800042780114944038) (lf 5838921751)) (node (lf 1564861) (lf 8264916049926136627228) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1130537656016338952) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 8559928836122088685576) (lf 1040507) (lf 1040507))) (node (node (lf 10773348923200854310916) (lf 900827139535339566) (lf 8560262142076933308496) (lf 10773348923200854310916)) (node (lf 614467) (lf 1144014369366392862) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1130493676355878932) (lf 17248821469) (lf 17248821469)) (node (lf 3375385) (lf 1152999579327774732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 738671707447132180) (lf 4630683653)) (node (lf 61026049810447) (lf 963882476215304259) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478797) (lf 882806692436803640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 94562496643088) (lf 8560118002699601379364) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 1144009971319816208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 7896125307828606435400) (lf 14564237461) (lf 14564237461)) (node (lf 16577880243) (lf 140754334384208) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155863) (lf 105557613084702) (lf 8560226100085774745656) (lf 5973155863)) (node (lf 4362575925) (lf 7896026204447548293148) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1130511268005314572) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1153003977105915912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282355879) (lf 900818892459933748) (lf 9076861052532334362712) (lf 12282355879)) (node (lf 13758931077) (lf 1135024762163740702) (lf 13758931077) (lf 13758931077)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 8707691942095406694412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 1153040261795479572) (lf 4764803079)) (node (lf 4362444817) (lf 1144031966183538774) (lf 4362444817) (lf 4362444817)) (node (lf 14027415695) (lf 7896071253637961613364) (lf 14027415695) (lf 14027415695)) (node (lf 16980484269) (lf 140754334187576) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 117653516083216) (lf 1062939679261245476) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 900825483422728208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 140754334580840) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164980977407000588) (lf 138551552344094) (lf 7969930296323065118788) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 810742494416699422) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 1107970729880502284) (lf 1810637) (lf 1810637)) (node (lf 17249067233) (lf 7969876220142187741192) (lf 17249067233) (lf 17249067233))) (node (node (lf 15637880997) (lf 900827140072210486) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 9297969755648862617644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1071941933532561430) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 9002983962463372509196) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9076626829067826954262) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 918820090991050768) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 9372080995515052818484) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958119) (lf 1130538759554515012) (lf 1958119) (lf 1958119))) (node (node (lf 1946329107) (lf 810737553593761820) (lf 9076770951952484466724) (lf 1946329107)) (node (lf 532537) (lf 1135030259721961488) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 1130504670667014152) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 140754334695542) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1835164) (lf 918828892922937388) (lf 1062963868517138502) (lf 1835164)) (node (lf 12953575599) (lf 1135002771930857502) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 972862741193359374) (lf 1827031) (lf 1827031)) (node (lf 3449251) (lf 9076734907762302648328) (lf 3449251) (lf 3449251))) (node (node (lf 8633859947400709554314) (lf 900825489529700416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 9371846803936382615596) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 972867689868099620) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 7231862345302922264590) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 8707601871202370748430) (lf 548869)) (node (lf 3020201997) (lf 918839882200670272) (lf 3020201997) (lf 3020201997)) (node (lf 128107668971721) (lf 8265105209906579554348) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3252619) (lf 1044917583901933590) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 94560953024528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 7527172402059630149686) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 118757658394694) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147925139) (lf 864776894858919964) (lf 9076843009546522525732) (lf 12147925139)) (node (lf 105565532897460) (lf 900805692213149724) (lf 105565532897460) (lf 105565532897460)) (node (lf 729175) (lf 936833943771676680) (lf 729175) (lf 729175)) (node (lf 7986815033) (lf 7231754255613330292744) (lf 7986815033) (lf 7986815033))) (node (node (lf 303139) (lf 1008913530458210348) (lf 1062968266563715142) (lf 303139)) (node (lf 1144019871287656622) (lf 918833285130780702) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517712) (lf 1071941932995690510) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 9003056017858387312648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3375437) (lf 8781587005880947834894) (lf 1597587)) (node (lf 1062952877763625100) (lf 963880277192015939) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 9297978763947629002798) (lf 15772246155) (lf 15772246155)) (node (lf 1908965) (lf 1130522264866586662) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049483) (lf 3408255) (lf 747687702794911780) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 918828887084204048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 7896107289032050409536) (lf 16309182611) (lf 16309182611)) (node (lf 140753462198504) (lf 972891879123910736) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 100065692762246) (lf 107213926793246) (lf 9076861025044543668262) (lf 100065692762246)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 698136016963354636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 666607516339306504) (lf 2072701) (lf 2072701))) (node (node (lf 12148056197) (lf 1008901980485607470) (lf 9003056057440805912656) (lf 12148056197)) (node (lf 1613893) (lf 1144019866924613662) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 882790749048438804) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375389) (lf 7674521151578461880332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 7969822183543728963604) (lf 13221568645)) (node (lf 131404458746023) (lf 1135019267223158860) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 9298122879135705120814) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 1130522266074546232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81604190059559036492267526) (lf 107214463729680) (lf 1153022670682914852) (lf 81604190059559036492267526)) (node (lf 105015777091751) (lf 963869282075574288) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854691524) (lf 9298122893429356281928) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566517) (lf 1130534362850115672) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683465875464) (lf 112161125400606) (lf 9076770962947600744504) (lf 1261038683465875464)) (node (lf 4094074909) (lf 7527172387765978988572) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 972862741059141644) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 7969741112153366380552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059360903) (lf 963869282075697204) (lf 1153055660595642472) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 6641611587432091074604) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1597603) (lf 738675561106538518) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 1153029266142167052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 6789140491931134230550) (lf 4764917767)) (node (lf 1466419) (lf 1144037459110920259) (lf 1466419) (lf 1466419)) (node (lf 130856783577290) (lf 9298059832039456702516) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104127393965) (lf 972885282054144068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389073414974177288) (lf 138546787147792) (lf 7969930278730879074340) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 963880277192015888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1130480481410842632) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 1108015261108060268) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12684861581) (lf 878297596391964716) (lf 9076734940747651481668) (lf 12684861581)) (node (lf 4362592311) (lf 963864884028997662) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1130484879860072462) (lf 16980353181) (lf 16980353181)) (node (lf 141304224555201) (lf 972852292208869384) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127554490237064) (lf 963870386754863158) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 140754333909014) (lf 15638241445) (lf 15638241445)) (node (lf 3506485) (lf 1153051256375050252) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1153011674090078222) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 963875879145463872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874766045380) (lf 9371954890327439704108) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16577798375) (lf 1107975678689460260) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3449251) (lf 8560226081394077073430) (lf 13624270987)) (node (lf 101716973740197) (lf 105557411479568) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843409) (lf 9371846809433940754486) (lf 1843409) (lf 1843409)) (node (lf 17114718383) (lf 138004279394374) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 9076626837863919976486) (lf 810733704834072708)) (node (lf 1007677) (lf 1144000075715035164) (lf 1007677) (lf 1007677)) (node (lf 729161) (lf 1044920334828765192) (lf 729161) (lf 729161)) (node (lf 7852466233) (lf 9002641686692668473352) (lf 7852466233) (lf 7852466233))) (node (node (lf 1368227) (lf 1144021519279570988) (lf 140751984590918) (lf 1368227)) (node (lf 17248559295) (lf 1144013269854748702) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 1130538755930636302) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244301) (lf 9003083039456151584776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1153049057485979662) (lf 1409359877)) (node (lf 4228243495) (lf 1135017068199903304) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 8265006131814288850990) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 89620666875920) (lf 9002758795676143108132) (lf 112710479093893)) (node (lf 31339772698647) (lf 1144008871808172048) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443400389) (lf 7896125303430559924288) (lf 16443400389) (lf 16443400389)) (node (lf 140753327947984) (lf 1062963871671484496) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117659959222406) (lf 98966985670686) (lf 9076680890955053170744) (lf 117659959222406)) (node (lf 1466539) (lf 7084360458003596869660) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1153002877594271752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 1135014320159031342) (lf 1153051260938453072) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1135017065582231582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 936833944576983060) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7969732107153134878732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 936830091722801172) (lf 11074183301)) (node (lf 1071952929991475342) (lf 1144026463994478659) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222791) (lf 105557613084688) (lf 8781532974780047196196) (lf 11745222791)) (node (lf 135802102669479) (lf 864791188308672528) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269451923604) (lf 9372081006510169096264) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549813) (lf 140754334449752) (lf 16980549813) (lf 16980549813))) (node (node (lf 237595) (lf 117653516083230) (lf 1153056756886061112) (lf 237595)) (node (lf 8389107741) (lf 9371846795140289593372) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 7674674271766769500168) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416508069) (lf 1008913530995081268) (lf 1153056760375722092) (lf 12416508069)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 882790749182656534) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 140746884169740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 8560027923010472411158) (lf 11208302727)) (node (lf 12148170899) (lf 1144052856904466556) (lf 12148170899) (lf 12148170899)) (node (lf 130856783577230) (lf 9298077846437966217268) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826438291503) (lf 1062957274601717828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 139651063988240) (lf 9002947946860493013028) (lf 12013707411)) (node (lf 3825655861) (lf 963882476215304208) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 698140414741495816) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1130537662861443182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551816850382935736334) (lf 819749701120606252) (lf 1153040265016705092) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 810743593928343582) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130494775464869902) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 1098953083654291464) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130504672546062372) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 6051207674188580175886) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 9076626824669780443150) (lf 1138823)) (node (lf 130304812884133) (lf 1135012667535679552) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045320) (lf 7379508373079091216430) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577781927) (lf 1130504672680280102) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3391869) (lf 1153040261929697302) (lf 42333143932939)) (node (lf 134702859493557) (lf 123151745007632) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206729) (lf 9371864823832450269238) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 138004682096710) (lf 17248936169) (lf 17248936169))) (node (node (lf 3691241495) (lf 1008913529384468508) (lf 1153029267886997542) (lf 3691241495)) (node (lf 417835) (lf 7379472334386467536924) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 1071941932593037320) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338057388088) (lf 639585918575034376) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 55528894341157) (lf 864786796906020910) (lf 140753326932038) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 963870381587218462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890961617) (lf 1130485979774369812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375377) (lf 6051171644292049518604) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 7674521155976508391444) (lf 2483134469)) (node (lf 7449468943) (lf 1144024264971190339) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 8265042160611307880494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1130537658029604902) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 4496539664) (lf 828752496087728164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 963865983540641808) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482329) (lf 9371909865326282195008) (lf 16443482329) (lf 16443482329)) (node (lf 16443662547) (lf 1098992668690514000) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877333) (lf 100060054863902) (lf 1107986671322316856) (lf 5972877333)) (node (lf 2056363) (lf 7084369465202851627036) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 828747552983023628) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 7674521149379438624776) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10847144907794593103878) (lf 819754099167117364) (lf 8707908156658962727000) (lf 10847144907794593103878)) (node (lf 15369576645) (lf 1135019264605519902) (lf 15369576645) (lf 15369576645)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 7674674273965792755724) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 7969930269934786052116) (lf 1006706695)) (node (lf 4362461229) (lf 1135024762163740739) (lf 4362461229) (lf 4362461229)) (node (lf 8707854107422429315212) (lf 8264961099116549947444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1130538758749208632) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898509) (lf 112155286855696) (lf 936838887815823396) (lf 44531361898509)) (node (lf 105015642742935) (lf 1008906378532012048) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9298167931624653324364) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800691) (lf 1130534363923857512) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269899) (lf 123158389325854) (lf 1062957271447289924) (lf 1269899)) (node (lf 16980123837) (lf 9371909845535072895004) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 17249067261) (lf 1153022668803866632) (lf 17249067261) (lf 17249067261))) (node (node (lf 15637880999) (lf 1144021519816441908) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 7379508371979579588652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 972862741730230294) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 1153035863212032012) (lf 3178801) (lf 3178801)))) (node (node (node (lf 747680011046158471) (lf 3309933) (lf 828744799506333718) (lf 747680011046158471)) (node (lf 16308920467) (lf 810733698323546128) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 9371909858729212428340) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958123) (lf 1098986071620747332) (lf 1958123) (lf 1958123))) (node (node (lf 14161436819) (lf 774708756574732316) (lf 8707836070477622345764) (lf 14161436819)) (node (lf 4362543157) (lf 1008923970718318608) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270019068054) (lf 747682759421771784) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1144050111280234678) (lf 1130538762775740532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572064459407374) (lf 878307491996762156) (lf 1153052359644790852) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 918829986595848222) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 85221681184782) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 8560226073697495678984) (lf 3326211) (lf 3326211))) (node (node (lf 15772000427) (lf 1144014371850010678) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 7896107278036934131756) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 137999715713060) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1153003977508569102) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1044913185855422478) (lf 1204363)) (node (lf 1062952877763674276) (lf 1144021520621748288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 137999849930790) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217707533) (lf 3506557) (lf 1153055655092715542) (lf 42334217707533)) (node (lf 134702322458773) (lf 810742494416699408) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 9298167919530025418806) (lf 1990867) (lf 1990867)) (node (lf 15906709713) (lf 138005219033158) (lf 15906709713) (lf 15906709713))) (node (node (lf 30238650327059) (lf 1144000075715338268) (lf 8781587019075087368230) (lf 30238650327059)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1107970729612066824) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 1152999579059339272) (lf 2072827) (lf 2072827))) (node (node (lf 10773348927598900822020) (lf 918829992434565166) (lf 8707836094666878156880) (lf 10773348927598900822020)) (node (lf 680003) (lf 900825483422728222) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 747682760227078164) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408153) (lf 7674512144379207122956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 96218744414351) (lf 963882483530252364) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 8265060175009817395246) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 1130511270958104632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 107213926793232) (lf 8707691955289546227748) (lf 918828892453707908)) (node (lf 93696104703966975552176150) (lf 819754091852234768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449493) (lf 8265060189303468556360) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 1044953871208480856) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 107215269134366) (lf 8707800052675719594040) (lf 3825377289)) (node (lf 4362575917) (lf 9371765730346996776988) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 85221546967052) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 738665110377365512) (lf 2089087) (lf 2089087))) (node (node (lf 11745419399) (lf 900827139937992756) (lf 1153051261475323992) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 1144031961552699422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1107970730417373204) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9002839847275296391180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1153049057888632852) (lf 1543626759)) (node (lf 167130062766124) (lf 1135030262339436640) (lf 167130062766124) (lf 167130062766124)) (node (lf 14966988943) (lf 9371810779537410097204) (lf 14966988943) (lf 14966988943)) (node (lf 15906480301) (lf 107762541969476) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 123156241842192) (lf 1071946878650204196) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 918839882200645648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9371954913417183887446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798647) (lf 1071986464089030764) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998020038606868) (lf 139648916504606) (lf 8560226106682844512324) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 819749693805658142) (lf 12684992669) (lf 12684992669)) (node (lf 2072797) (lf 1130538755796418572) (lf 2072797) (lf 2072797)) (node (lf 17249067201) (lf 8560172030501967134728) (lf 17249067201) (lf 17249067201))) (node (node (lf 15637717129) (lf 918834384642424867) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 9371756731943835041836) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1130534358420930582) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 9076770938758344933388) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490004103) (lf 3285391) (lf 1153022669743390742) (lf 13490004103)) (node (lf 31339638464533) (lf 963856087935844368) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010118275088) (lf 7379562420672666271798) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16040911023) (lf 140750642962500) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 878300893853155356) (lf 1153040262869221412) (lf 3557007381)) (node (lf 106115288719541) (lf 1144037459110920208) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 882790748243132424) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 5239505895649074839560) (lf 7986913385) (lf 7986913385))) (node (node (lf 15033958556) (lf 918841537910636588) (lf 1098992666072973382) (lf 15033958556)) (node (lf 17114341567) (lf 1144009971319816222) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 1130522263255973902) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 1153035862943596552) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 900825483422752832) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 7896125292435443646508) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1044925283906158628) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 738668408912248846) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e41689344a6931a5c879534582824d129a3c231036d4cee86b860b0312439c02e90f12676206c42787cf03720ab415b814120d64d1691f903ea6871e349a0c7fb103a4af299fc13b20d54cf60a290b8a6770e6c30384d507954ce624e84faa66f168c28c5335897a40fa999c4ed264b4c9428c47c78f8e43ba998c141207d4cbe08e83caa65b48a440b531391264c4a995c13920d54ca637b86f90c2649fa993c84f0f9d4c962d190f289cf13ac2738544800f0f2494c8868800b01d485490d70c1601c48008001000a001c11881b70fa21fec40e83cb09a6135409582d121e14c8e11981b6a6431e3498fc7fb103a0f2298ec14521cd4c6e3a590f2a6330e6c1e344f981b240049648249047e4b9c2278445043e119c1a98579030113de27b853309f14c5e24e84f4a62b1ad42f785c8a62720341d7531180920594964530f806200b47d6530d8c0e136c1e542e5909e1e2a171c2e3064e0b92985c04125b54c2602f808500150aae0c482aaa60f04b40088082a60b1f34981c8870f294c06008800d024d4bfe0068128855717fc03281b8854f0aac18f82a6a5fb054438e856d06f21d148ee8172a5f715f427852318b021a043a6412f870a48c2095c12f003204aa97cc41d08d14bde076810ea5eb12442ab8458a5e722743eac8850fa94bc6237846725df023c06852ed902a4af2975c5f3035d4ba616d82d103c912c62588544a5cf021c05a52e58d6a1b4a971c6b5227b17bc369513b813e3f527f1c38105b93f7689d913d1fc646727ddc0ed02513ee67ee8fb91f761c2c7df513da27644f27f1c70f234d21be3fd886e9fbb3f8c7ee870d1fb13f8e388870f1fc546864488815079106760c38037041a067289dd2e323421c3489d52e38e221c2c8a052e18d6a4b4296fc10d05494b7604380d0a5b7021c05c46fb8e421c7c3b546f78dee16e437d52d9831e4b5e30b81cca4730df491c47f9915a0c6c40487f8a5ab0af4969c8a90fdb223c3f652d18c261d2c37a52cf894e158408284caa59b1c8419c52cb8dea1bcc16d84f2a593021c05b52c782ae054c05b52c5893e1b02961c19103ea00a2953c05d254d4b0615881b8a57f006c2e452bd8c160f261cd83c8a5770e6c03483caa57309b419c52b7831e18542e452b5900e1e12959c57908d14ac6035928e8f8301f43e088930f0d1f6e44387daa55f18740db92ad900e21a2955c8910fad4aa694c882ea54f0e6c1e4807d102a22443c252a587ea0f6c68252a383e6092a950ce5504fe36f294fc39b03121f2440a81b90dc20f2a44bc2f505fa31fa3bdc8970ef6214c2c4488d91361c543bec77d11194a761a1872aa537152c39443ad87320eb21e2c39b07894a664488814a52f061c0ce472b8e361caa94ac06d01051ca638d8728a5271c6c1a4872aa5230e642e883e707594a3e0f9808d01a102fe3678738817702ec00780bea51b15741d98452a5171c842bf86ef0ea14a260a88371022e05ca943c6cd0d921722942c71d0db61d02941c34d0c8a1cba940c85910b6201239dc72106fe15ec3b087510c260d5c2ac873b0c6249ca93fc57b0e421d8493ec37f0ea549ee2b98151023205c493cc4e124ef48843db52758ac61cea939c71f0e721cec35a85e90b911dce00587730ee111060458441017149c62c5874724df228c42847a1911e1e82936c3850ea949ae2e9819c898312bc2608544a4d30b6c3e35267811a08fc068526584ea0ce2931c26d05bd4986068801f0251497e1ae8361035d488e0a99222a4bb03b409647558e421d5292dc3a1031a014c0145259893a151292bc55d0a8949560f9821ca4a721a443cc89110f1361e6c48d870a894946925886aa49f17cc02983be9023213c408524d824e007c068524b91261f023e3c6b50df11de63bc87c68127055c0495249a4320eba911c545064a05b23d9d2230f65491e2ab841d090e114a91ed23d0f65491633582508f071ecc3c188510b1548ce3479232a487063c0e6524181e6049a91fc0ed024d48ce20e9232a47b2294428523b82160414014523983e6094291bc55d099148d6912858aa467121423652318e4216043478752a45f155c248845299731d5c3af8cb8a45b203c3c7c8870f1d21d64438874a4571c7c39d52299126203241bc8a5106d489e3d488528fa722643e95225a3c6214a911c8a5112920fe42d883ea4431df441d521f9022213c3e2521d86a6481a90dc7e3111e1eaa3a7c7210e9d4866406889310d5485e36383490e5948563f1888f1135484e0f9824ca4231dfc44f520f812a18ec903520d8c261bd2905c8a31129480e1a3920284ab0b9c1978254a41306440c98338a40f07cc11152058e3e0d84333873ca3d31c6c8f452038e36154c363872ca40347ac1c551ff8ffe1ea644c87a8a3fb06848fdc359043947e61a1833f17f51f8644c87e0a3ef0e8c1d28544a3eb03ec36184caa3e709b48f751f186860d045a651ef83e60d6419c51ed829e154c0af51eba3c61ffa8f4c5530e59217e3df880791221f223c0c781100d1dbe3b7885f0b59479e0768028a3cb127426551e39132225a8f0c7fd23bf22943d951dd91561eee42d87ba9147229445151db86b2087a8ecc8a3114a1ff23bfc77f0f5d475e0a7854d0682057a8eac1510ade0dac0b9458f883e11422c6c58f0a3616328e9c639066a15128e8c42308cd) (ReplayFast.packedGroup 6 0x1486b83e1078e439a237c41d0a8911ae235853508dd100686b800521d2100499590e707c207847a0487d910e21f2995d0e903c24caa9a0c20b0bae10cc323532b9e824cac8748005079e0f5c86585e503ae01749b480112152182c1cd930102520ab4269934126994da61d08dfb1bf20efc2ae84a9083a4d2a9add2ab04c14d2e27393750a894cae00283d7219612f481f813320d5100686b840126554d063e887fb103a0f3299ac3cf01054cae00283cf21ce0f4c86583e10fe23d02131c18904c5100620090d6901b19cc3cac7d10ff6220a200c401078e3d04854860b00d2062400283cf266a400411881b70f9a221c3ca932b019202144065335878e3d0400283cf272610041e38f41266a42a485c8069000a0f3c8748dfb0fe24d0487886090fa21fec40e80830022182c034839b02524d1e26983cca683183c27685190aaa4d0435a86bb099d4d0637c86f305b21d742bd87530d06498299ac3c71e8242e400283cf272241aa997d0f109b60f32995c0d5101b4d247d647f1808e020a1e3c00507ae432c1e390b888031fc420090e68fe3001487483e103b23d02200d0e9080242e222cc8a50fe20c6a200c00503b23d041eb90cb078f04fc99a41cd8aba1162002c1cd21d210040f090e9039a435c40690a90c163d0420083c700e2400402a80d909d21f24448878500fa4d2c00290e68f1743b431790ea89d306249a343c7901a42a402a906b21ae3d043c5937f21e204ec873934b026640fc30584010736037c7d69387097a432c1e3880b09d222449a68815265d1e2e7a0906b0276439c9a5880d21ae42a402a807d0c160e6c3c6878b0ff6213c40e87cf079604749a6531d8af2169a976c6b50de520360eb84008f27203440b4401a1ae4c7485c806d20d61e4c03790a900d64004036906b21720e6c02a800d002e37ec6fc840d026a40fc995937f25da43c444880d510163eb42008165219602dc9b4842907514cae03790a9217201b483582af00d64004568823105f62acc561826d1fc54c7685c90d71e824c7485c8055265601d4854934b073604fc81f92ed1122202c1e3480d912620341e3d369078d4c9e2d483c88eef0abc9a641cd8eee07347a090e903c2435c85c939520d60e6c0ec90a900d2182c9938083081a4d049ad83cb1036213c3e7934d055a48fa9adc4d3215201a4076935b02594d0685c934121cd4c9e30580690312003c00880411f5a035480080d1024e4af411482ad264e206a9cac06707360764854860b055e4d343e887fb103a0f2c26b90e7081a4e469c88082a727010c041539180864e2e09a903e89a312fc87744cd899a14ac2685341828640fa984c069268218223c9c13d21cd1dde0e68f4121d207849c54771841643aa063c60b00d206241cd808504624c243bb87750ee21fec4278893103a1f3c3c983cb03760484063538ba1ae42e40ec90a927161034873860b00d20e6c17a8507269a4ddc1e5538ba172020c17a82fd05f6010c9c58ad0a71f03249818818a64f4c9c0dd538d8a7614d4278538b95862b7413683510541098e0db826325574aac3e453498082020a27cd34921d9073687484f903994dee1d0804d26f513e627c90d6a71342a498f934ca6d312f425f936921954e1e6fd8df9271113e606f8fad09f2439c0a28141027642e481f906b0092059497b9351860a05ea27cc0df1f5a13e46fd8df9270e42e40eb90a926a243c49c4c4012196176c87784bf207e04cc83584ed05a204aa9c3c139027e41ac81f816501da04a4288817ca70b1074236460983121822323c62f0c8d4e0e0b280b6a703134c37b535d82ca05ea27cd0d709f24d74854537f87360adc986934d26ef4c9c40d535da6ee4d44878535b855a4d049a653518312181c02e80d920024df440d884f0f9e4d340db82ad056e08a4926906a89f34ddc878805d01b2037c8008fad26fa205c449880d26a200ac019802f219640fc0b284f925b94d461cd935d26b64d429bec60707914dde9bb90d6a6f7113c1df5377a6f64ddc854537ba6a24c7409c906b05b613b4095444d889a11142a2537781b2037c80093771f594de62be8544a6b704fc9ad53778c16016c0c492dd045206dc9a0d3410fa113a61cd93130f9510061d085e5080201341df844d088a12a42a284e926eb164428c537387320eba995d32b21714dc63018672a6df180c1e4536d82ca012405b536b837a1bda98fd31f0fa14da62ed90eea6cf01741e453658d720ce29b1c5a9254d4d8603e814502760504015930f217241ac81f8165053a4bda9afc89310c216b29aed0e7028a4d429adc3c7207d4b060c4805b0c131824960535789a60ab409641cda1d24d5c0e653598c164a9a9abc69d21e54d561cc935380660eba9a8c1d721714d3e3d487b4a67707ec19c41cda1d643a486b933b039a43a29a6c1890c1606e29a1d31b21d907369a581cd21e2181c95343c7897a0ebc86541cda68642a402e934b00fa1e343fd8883103a4d3483581cd059e04e485c41cd8c22063c1cd81cd045243cc9a7860321da1d2c37b84d3078d4d3e1cd83cb09a61bdc39f874b21da18bc338534d8c22063c16d84ed039a1bdc114873f21e61d2c876862f0c0619c29a1c05d26964d0c03e534b806600bc81f9345897a432a99fc02f254d4cee873814521724cec0eb90a8a677439c99d933f028a)) (q (ReplayFast.packedGroup 6 0x61c0cc419f830e067a0b0c14f02c1058e0a7816282b7053c0ad415d829e05721d4c39907510eae1cc83aa87630e641d8417782a205da0b9c15102e505c60a88170837706240dd41b3831206ca1e5c39b079506de0c481b6836b06240da47438e3a1d0a3a4c71d0e911d1638e87448e831c743a048098e36485a396c71b0e590f361cd83cc8e5f1c6c39747478e3a1d1a3dec8090f791ec640487b08f4b20243d247f390b61fca3fdc85b10b11e8e42d87a28f1b1fec3c64775909e1dd240dc84f10351e464278790905722144154825910a20923ccc8850f31208e44788228fc7223c3f147dd91321f723b6c8990ed920a644c88288feb22943fa47e9914a1fa224dc87f093509ae43f826a9067221c419400b9122002a2d6c8670b59211643285ac9087218c2d64527909a149a41ac8490a4d1fd642185268fe7212c29347dd908a149a24dc83509350c6e3fa831a8edb1fcc18d426b8fba09aa005c76d00151dd63ba800aa4bf018c9b7524f80d24d32918c18d25d5481639192c4833b17640ce51e98e4248c2879c069257943c638f9274a1df1c8493e50e9831a497a873c07324cd03e60aa80f88d831c8c36041fd832207f23a6c7210e991d4639087508ea71c843a9416d82a605b20d7c18d035d18e639286388e731c7c39c47378e3e1cda39ac71f0e6909e60c982788e7b1c7c39e50d7869e47a21dfc3a1077d1e2e2c0878aa1970e0c94550b98742493a854c563240941ae03180691ff1220e22483be8f8f0cbc19482de800b435c00280692152220c27381d50f8e42e281fc49d09e1089e00881288443088419082269e8314b423648938d0a1aa2441c00520d6019c86b47d18d0a1ab2268c165021e007c05a4005800a435c26887d1079e0f7c1ea90e7219612ec87786ff11251f4626890d709ce00143e890b91e82439c382870b21e243bc87981d505a21ad444190a89e834c6c00290d70bfa3d04878903f21524a7c44888690c3940fe3e893609e834c6c3e890b909a2001486b85fd09ce075427682d121521bdc95793428fa3134400290d70bfa0bd49c487c7800a1c443e390e689a341ac268903f026e439c09a90b921e6168c9a344d1a1ae001426883df07aa4d1487344d1a0d6001426890a921d2435c00285fd07363d043fd87d1269a04741e5881b109e21b49a944d189a24d869b090b889a3001438884d0a6c3075427342d985b2049a874c5cf0ba243a28f9c5eb26f51fde1c091f28f5f1ebc18d885b0fed4c6e98d8004a6a700149a5c5fd0c394b463fd87d0a4e31d2c37b47c78e0e43c430b84ed05b61f1a876c2c30671220e00292d121da19c60c485fd073608cc95781b70b561f443fd881d11060f2c33884d324e14d1e1ca8182a67b107422a533380d6020a987c613261d4abe0c48233255d4ab6956861ca66318c48e8531f8bfa4c7a997c0070c394cae29d84faa493107423343af873217441d750e9a492432a261c39b21d112c626184b0a62721ac1cc85d126254c961cc85d126a506e60c481b8a637173c98d53238bfa4c8298dd0ef0ba212ec865530f8e961bca96bc0d300f949c639f86f6a00301d40c782db25ad1f1e002870d0f8d3d0640e8005102b17f41e444e79e82139c80084d3102a435a7d6c5ab0c39205600283f7073617f402e83cb102a22440a2813b02821e1485c906b207e03b438590ef053a4d8406f8fad009249b60b2810ea493131487750eb819a00a2800c0051e82139c30d900103ce4cc409d906b00ea0b3492e50e989ae0f2a800cf41267a139a423c189264520ee26e85271076223c42344d1a1ce001438684d09bf717442fc861c89cf139c8734df981be01f2430c5fd000d1e4e319854489cf001430d81ed0f2641ac0f38f4121ae139c28982cd025513ae10a833889cf017400283e30bfa0e6c1668075031e04ac26983cb102a22443c29001207e03b4275805d1bf637e425c84e723ee2184015930f011600a2800c05d000a0f8c16680751bf637e4017807d01b2037c8008fad249a490493382450672059c1c8817a91274ccc878486f873200cc92447939e8204cc81f8059000a186c3c984bd08251e4e992886f000a435c2fe839b07c61e4a437c0332689218600285fd07360f8c992879389a61e4c1e547d78f1a21bc30e47c990de1e323c5c68f24d912b62568544880319cc2d6887b112621821e3c56d24e1001687480051e82078486b8401000a3d0403790a90c1601b48358055073643a485c87770fa21fec40e878b21ce0f1c307932e8f171004036813d20d50f1e20080051e8201b483590b9078e432c25e938a8ee3056427cc38902f50f1e20080051e8201bc854806d20d642e486b860b00aa0e6c3bb87d10ff62074997840100aa435c0028f4100da41ac03790a90eee1f443fd8883103a01ac80082310c1643a41e385e121d613e4876931b0b620e6c9a386f289f318bc33943c7880200147a0805521ae01b4835806f21521ddc3e887fb11061f2c449886100d64004118860b0312006c00e839b21d20f1c35886b521de176c2d690f30d2e1a743c543c78b9218b433984f8800b435c00283d721960f848738401003a003487485e5079e12a41df855d097a40fc02a8dfb1bf20f1c0eb90a90c1604cc8358071200208c406c84e90f9222443eb82612696111422187711f5921ce4498872878f) (q (ReplayFast.packedGroup 6 0x4362860c16502f942f60fd85c8a15b14cc29d846ca0db431483290bd0e1e037488291090a1a41b435a91030df21bcc11b81bd0eba2ae2832d0c50e221c2c06e90c7218642b4286906d0e7e120c860882f0bf208dc83250e18712060a86fc41d084a4e0a839d073079142ee94c92e88c5b018c0c783cf081e42ec87a87070e1a17f487e90fb21fe0f2430b886320da206431690f910fa42da86dc5390a8611a285bc2370ce519d685b87070e1a438c87090e50c2e1ad483686f30cea437a859c637216302240fe50af83f607cc33446758e7e17e411b867524a61872856d0c525da430a855d0db081a4362835d06f085e41aa853c395201f160c0c1500d8bae021401c820b014a48b41d6500b8e0e1c34806900b20da403a852d0db0e2242da851c42d252141ae9c8847ea0cb21e433a50098aba06ee20e84508197032c08b81baa007160c0be4fff914a4c727fec7a923ad3fe614e84c68ce332e41e78671081a188c0f08ff9214642ac3878709215e42c483290b29ff33fe47fd90031ffe1c3c384900b201a1ad49b486f89ff301847fc927521b13fe694590b70e1e1c24870906b26e919c665c83cf0ce24014856928b21b53fbe2aa84c88ce332e41e78671214a3fe403285ff1ffe216c80690a72006100c7fe85d1262a223c4349009100e3fbc15550a78e16402c832900ea14b001465c8671079e017c93890a701ba17f41e48819253220cc43490a5090549c665c83cf0bfe49c49a187cf100e206c43490f3262a432686c8403219149c61e787050e164dd49a187cf103643cc870906ba1ca4196836846a9fdf0ab4938900e8ce3079465c83cf20ca3fbc7fc8fff0bfe41ac338900308063ff48e9c007262919c6382870b201a402c80782d120da19c48045065800a32e41e7906523a6429c06e80630bfa0f24982929910d2429698a90a50806143494f52e990d24c528e9c3cf25d201848e985ff079e06e4965880721b221a4201931521914ba638292e902554dd6030927521c54ba615692e92596438a86ac5d10c3a21a44039342a0d341b486a500790d23fa694c90f29f2f05a42a24cb9800a089c65c900720d23fbc0378fff00ce07640ea90051ff617f49ba886b10d248a494c83cb09ae400c9a48f9720de3ff409a84bd1fd14dd630e93150b9e1c447fe900b0976400a834d00703b241a295ed229076141ce954847ea0d300141138cb9200e41cc834524d820e03e2837c039257941b635a930ea0d341bc83485fd00c60f2440c883303aa41b406e924d0905401e9ba90071ffe3fe41138fef197207849c45219a4322eac08b8c88a433047408c8b92a00f4dd41138ff9197240148038004875348641d453a183724ddc1e550079ffe17fc9d090f301c64a647cb8869262a18747fe85cd23e6401a9d0d03d1fdd4e269cf8ffaa6eb32e4113800501ba40f483245cb88fe187421485caa6d30ab496553078ba2223a839c0dd207b2b9c08c8a909f5b06dc3e6880710fa21a47d686729973089c81e8fef000a32e49839369097a3fa40f081351ff540f683981d920e632e4113800526ea075481e5387863a0b9a986c047255f17941df50739972001499b90b301ba4abc0f08cb9266e431c65c9337044e41cc02f93a521c94abe002930d044e4dd402f8231271206dc3e688330fb6037495780470106005c9d08085270e098c130838903fe02e421481830b0612029d0d38901ba03229c4c5ff0c16436a986d0a707b642b281ed2af097a4c3409a903ca70f3ec41ed8faa819308c406452eb81ba4baa65cc00519724e1c80183d91ffd32e60ec8cb8a70f00149c381e119714e1e002822701ba4e1c02f938927420f6485593a58c161ddc97587cf10364e8e08c83cca74304f486c45cb8b960efa836d06d20ce1c448375065a0ca018493a9068a73f0abc965539d811602da9cdc60f25d94e6699683caa72f132429d8452a72b107422953919066203a9c5c3bf0bde132a883c5eb2679431688390c50e0a42f29c4d0b707b242ea9c3d06d07b241a29bfc42101254dee6fa8df70a894dd683783db20d109561c08254a6df0cbc1735327a64e0eb29b4cfff07a23ff2113c06d044e4a529b0d21926294abe95790db07ce43229a9d3150ba200f4435934da4524dca9a2c42508d94c169a28fff1ff24c148795345890620bc4039299268a436c87990aca68b4d0c853906b10294d0e0308231263717fc0db53158ba21872986d0bd07b642da983d00507b63ffa982d2a909054bae0308231036e4c1406552cba1e64b169bb924ea57b10bc94852af87b60f44866529fa0d6400c93a90aaa517018c93a5285a4ce43ca941c5eb077d441e3848711220d49f6299853b08d103260649305036d32e665c90d907b643d293ad0f30c1649ae1189267903a498696881b6914b14a4452524d8b06146290bc57925f1474e156812aa07b41041ed903c99730fc41ec90da914b14b4234467180d219c2063c0d5018d226630b92ca912301c498344d180921342447c5ff255d221e2e6861c910b01c4926488380e2498243fc72523a5219e1d0888290cb016c274486387424c5242dc06926fd21661cd930c8eef01a43bb484f830e49aa426c71b250502fe38f80be8e771cec93f484b8ae24a12424c75d1971057e0a7815e82df05440b7417582a205d2398c71b0e61066e0c3819a8333) (ReplayFast.packedGroup 6 0x32a9bcc5e507fa219a9bac05f1f1646549ba806507c20f5c1ee91bd22e646b425e85a102fa060c25a835502d94dd68e5919526ea21f48935375a3964654301805f1f16074c885936980624a9a433c04d10cd4d8601992a6906b20ac41a53578bba49aa862c05f1f160fcc1f490c52379211e3028846a66b05949735303809202d2974c3d7232944161409104a53f177c1d651058bba067a880c3d707914346301802d01c24a9a864c41f0c71402e13682e0a00b3fa43c2406580be3e2c03283d7009a45ca448c22901a10eae91483aa8807206c1e4406580be3e2c1e783dd07ae432202fd19521a2452c02f85fd00c9017e868914b00be01960f091c480bf0194020805f21a2452c8828403002e01bc035912720624d0c3e58807249621a493891ad03b6442c44883d522e6112405c84bd03fe418401d884e9123017c882840300de449c03590312686201c4349271235a10243e7881b00aa0f2c269900b0a31100e03280410106441402f83cf0812100c8d6917324e2401494f886880cb43448a581d5224e224484d806503c247142ff81db22163f9401b8207109e1efc40384e9206206dc11991cb249621ac8829195220249c61ed861c912322447f2506b81c641aa448d0d12296076c0f081d52216471489385d30bfe49ac3df924b100e21ac9a19031112246b430e83db2329224602f840911224652868c05f25d2103493891ad21a23f9407181df2606442c110909b040e4a545529195008e0f448b95303822249c48d690d11fca038c97482e903be07648858221224e0b8c10382af1541434602f92e9081a010494a909b21a245cc25e9302a1a34ba40ef910b007e177c0ec912721a248b43e5924b252e00f40cf81ff20c209ec268532780c2217c274530589a6168428c5303826a4182938d27125d3017c8e2870d239a12ec8b9919507aa4c0c893806f238a017c97491ad08121c348e684bb22e643449c9935320c142c685883aca607471402f92e9235a1c348e684bb22e644148ca83d500d2223c8e5846124ea40c2974c05f0e1a473425d917321a20f9c98a8869232a401494fcfe9224d40161f384b91fca4c544349299200a0f22868d0d1238a17f48ca52718d46473a868c1d921a2449a935c037040e4a5a01ec03d04fe067a448c06900da020c01580450082442c7f28207252e1efc4039299249e0ab4448926989a60f32916c065055e06e2882c05f0ba243562e7917309764732802c063206240140e8910aa19f12749bc4ffb8aba4cf240cc8130ef2067a02fd1bd232a2064885805f0056011c02091731fca0f4c10390f480bf017c0369335237a017c8ca88191ff64714885806d219e177c86a50cf9ff647148859105245a45cc076803f20c24dcc4098779033e09fc867526780d2182c42352539fd21efa916c06d245a1f2c40b81d9224e01a4305924f26ae0f2a916c06d24523ec486ad0d522e5441603690d5880a020a7fdd10b21aa3fea87dc4c5239943562e983df0bfa07548939007a00e1872869c03f0ba642d69b990b1a452435240cd1bd03be471438881db2295032e0eb914a818f0fac87a405fa32a426c8589031018e3f948de80cb216a135c02f80410462182c40c91c524d6135c1e590d307a643268d691730bca219a40cc60b07be499c1e540cba136135c818805f079e032c8e285fd07962074968881909d2449a40cc0cb238a07547fd40cb879e426c26b903100be102c8d680dd2632206440e930325a2032c0ec91268197017c118860b019542c684d91bd21f642c485ad12703aa076485a50b1879e4654864910b0c1642c47f481e110d24714881c5d30c39440623091aca1f7031c7f2806b2691434e26b83d9079543260ed90b0818f426c8de80c72062434c86450f9808a020a864c06b219143d62ef9297243e4dca869d1bd079e426c8699127027a452c0ed81e12216471401b82070ba617fc871c84f21bf492c86ac86b0c39434e0ea90b0a1a3182c8ca40c7a1a20f3c06a909b237a465427b84d7027a2a548a5811321a6031c0ea9126a1a700dc0ed910aa1a303548de84f72136143c81e50cf83c2452a866c257156d43260418043026e4182863c70b2399431625e9172a16b3fec8e250b1827a452a855c7112379402e2cf91cea00b00fc2e9861d10d648a492583ad252e10a40ff930a9ff71c448a54fb1807e4dca65cc5ff21a921f63058069106308cc9424675a72a107429484668b9717f41ed83c910324a6441988690b9519c6124862d8c2a490a25cd36120dd12b625c84ac8987019c26145ab8c2e49a223fc47f0ce207640ea90051ff6402c235447f8ce2076433881d50cea018c0028cb9079e18b420185ab219a03744188fb1008211fc216887d220141b610a90418c6a42c243ec46b0d26442223fc005079e018c4188fb108fe00f443e9040a0d30dec1cb4831807210bc23f482f8b121f74429447f88fe20c4417922925324c9a43ed0c121be164423445ab80c617f41e48819253221f443493150c3a41a486785ab216d41a698a861d216a173c38390d120d2434a832c06324be08dc9c7462d8c5a43d465c80050ce20f3c235861520d918b633a8cb90ce218b423586710c2a001465c83cf20c9429613682a08ceb19c40ea8cb9214a13f485590c90ba219c41e78674a14b19c40ea90a4a18709d490250a5a14a)))) (q (q (ReplayFast.packedGroup 6 0x1322a1ac29f04a550ce1d083a308a150c632a86490b9150be2b68ee924de1622a16c65b08ad50ae2a694169dd30dcc77454298a9a505c9138588a84f1534a0b9425a44e162aa11c61f081d5086057816ca83f14ec29a84f4a83b05d4a0dd23d0b11506645191df06f24fd40ba866b018211c2995c57d265611c297ec49d0afa144c97d84f30daa044497e538589124e12a0bc34b01360582a0ad15f1eee0f5c8bd541387a20fa47a65411837a093aa07c1c305c54f6e1b18738a74f159c9ed42538be206ba127c2530652093a426c549274e2132a06c65b08a1502e0de82e2a7ff1d74341c68327fd502636a8750a80f06f4a02c7c70499500e2f381aea8031e0429353ff870a1d4a9f6c55927d94ff633581b106fa09329fdc54b10114fe625280f8a7ef0d5c91553f586f215d43a353f38afe43ba9f8c42501254fbe07d93aea7db1d9c91553eb853a1b4a3fcc71d0dba09a43fc8744a7d31b6c9f3c88d21ad42ae38a90ab0e8949160609244a7cb160487753e38eda1fac15c53e1837a09329efc5f10bda1cf2774c56d1dd14f76322854f0e614f6e1b1922aa7b3153c42653d7862e080414453d586220a2a9e9c66b0e8d4f460e38fe2a79f196432685c8a76f15c49db53cd86da1d129e5c83109c14f260d0826f05414eee1b093baa78f068415053c584da0a929e1c5751f154b4e15e92d30e894f060d882baa3cf0d248f3872c82ef0dc42b981210dc205dc15e93bf8fda1eda9ddc55927754ef64518746a7771d8c9d453b9a3c61cb29dbc6db0e894ed61a785530c761cba9d9c1a105454ec624e84f2a75f1b0c15253ad8dba32229d5c07300514ea632e922aa74f227c3fd8584a7430ddc1bc8b74a72313fc2c6538f86f21d149b4d1dd02e9485607f815ea3cf485414551cd914e46b68f18808a32b0aa48b9c32f043d452e194821ea24f482c396510b8e2a42ae3be88a8a0c30df412844ab89561512818c6e30e893f9608e82bc9f170dcc774c6dd0e8920fe21b882b0f5920c641f88aa8f73226c3be87188f33044436a82e088cb06f4125416b8f321ee2078c5df24d5019603891e680bf40c4032805f1f163ba4773846508c603c4019802f22e612c483040f181e20194818919500be3e2c23091ad07ba42ac9b440f180ca40c48ca805f1f1611848d683dd08c6119485588311dd23b9c3c387852452492c94c90f30792449c2d4818f00e6074c0eb910b229649ac0189105252e067c7f291cd03fe09fc0439061009213148b983ad085202f40b591f70a8a03c4014536981ca01f2997c07101da496a990c60b036d471693580df0f8142ae02f938f1f1520c602f8f8b271e465402f8f8b215600cc8b9802f20c2471425e8830a157017c7c591c507c617f499090aaa5d301cc33850ab80be3e2c03e80e5215646b28dec03101be1f049c450fb8c164da2863c57b0ea1431626982ad274142ae03284612061426e2f983fb10cd40c6862805f1f1640c402b909b22e600cc863807d0f0a201c855912709d2431402f8f8b2062015c84d91730066431c03e8787245216a49b950c7a062017c06c8f8aa18b426c8b9805f25d23e2a84dd32f213612f48de509ba7223f94997903100be3e2c87d91c526f246b406d90c5274e4e447f2932f00a2017c7c5903100ae01f409d81450062426c8a590c722154e9e9d390fb23894e9e3c2929927223f9499790ab224e4de48d690c521e6465287dd32f0e1643ea9c8d03100be3e2c069802d265e42ac89384bd237a4654305937587c24a9a997d06126ea4714855912700be3e2c017903100ae03649a187cf05ca4cbc03e537580be3e2c01790ab224e40c402b8065232a182c06c84e90f9e0b9403e83dd0d3246b29b0c339267f1ae413c51cb81b24d82855c05f1f1640c406c805723964dd48ca90d52216073c8a590ab00be3e2c2fe83e300be3e2c25e933f20c14e262e9926aa6eb017c7c5917307de00cc2e891cf80fa4d343c351cb80ca471434b91cea1ab17f41f180310c6f174c9c144b58c6e07f2032d1cb00ca471425a8fe526ea435488590df8ba617e486f926aa5af00b402b92d6a1ab4e448de90d527114e469c48785100e472c02f8f8b2722449c9d2c05b108d4e4603291c50e22073c8a5538980be3e2c9c4938f80ba46529c4d37500be3e2c25a8fe51bf300b46fc50d585ca21b49ba91cb00ca47142fc861d262a43529c1c7d700f94dd603291c500be4cbc7c544b580ca471402f8f8b096a4cbe1f19194a34301240b292f704f6206640c9372896b12d48ca50c782ca03b4839c299021d12d602f8f8b00ba472c03291c50bf212d402691d322e512d602f8f8b239601948e285f9096a40c483980d9254d41ce2358065238a017c7c58031006600bc885917320c217cc43383fb1063131486391bc896b021c02f8f8b00ba472c03291c50bf212d4019802f22e641849c18429089246b40729072896b021c02f8f8b1dd23b9c4189173234246b422484b5270646f40a09060a343017c7c591cb00ca47142fc80e5254d12d625a84a908bf117422f8544906301948e285d100be3e2c02e91cb019717e4997406580be3e2c9ba80e5235a037c7f2919500ca472c301805d019620c489340cb80be3e2c9bc9173232a019402e81d32216032c268d1a10f7d032e2ef805f1f1600cc0cf929704f607fc2689061007a) (q (ReplayFast.packedGroup 6 0x2f8c1778e4e8cdf055c0aa925b00ba34fc74a820b04c21f6443993411cbd100ea238d2f1c0e037c13087d910e64d046f880511b32055409f81331bda371c1668126830300e419183350446100ca238877288219bc0c08cf301be1ac485a8de88d63100ca2081810cde33cc06f8323066a088c01c8877288e00ac0ab86b124861dbc0eb8ded10fe1e243ed94431b7136462b7941c90ff037c01585430a7214c429f887f00fa01749bd487f827e36640288df107ae37d23b7c02b19e6037c0f68dff059a371c02c876f00fa0fbc0998df100a236623b7c5f90b9a150c29c85310a7e0b94436861d07c64dea358c5f70c2237d46ff805d0b9a0f8c9c141818cde51041918335044600e42018877288e055c0ce87c30fb6510c0c080d119d106063378323066a088c01c840310ee511c0ce87c30fb6510c06f82650a8614e4233815701a20e240a981810b4a3642337d44106460cd41118039080621dca2385310a72150c29f887f005634bc67285d9252e1efc403866f274a34ca337c62f1a5e17640159297249621ac3df818700260054a258d4d0c22075c921866f1a760e644b5876f0d62189c2e4496b8c0634fa337cd371a5e061c009801506460cc402885e51a520a842e4827f0d6225ac5e3876f0c0219bc6ae86e717bd512e2fc861d07c634faa20c323066a088c01c840310ee511ca208d2f0bb200ac0a992970f861f6c93a8d27046e13e412f54418a62150c01c804708ae0c8c19a8223080621dca238157288206743e188750fb64d04a2180d11ae5510e11b80d504c1510602381571be210cc5e682371b7303446b54877a88e381c2ec8d550a8614c40ce87c5102221dc02380511a2e36e406f944108aa3acc2188aa6a88305540a9813f028204cc7278ec51bba1684093830302fd21de6aa802b1ce6203621983b0880700e419183350446150c0aa81530a62055c92d804f08ae100c7398d551b7210cc1058b19034e03fc5ec44038072013c022815702aa496c01584030416203467f8da701be21dc70c90b58466181402d8d6d84c24aac0db487782ae055492d81cf027e38f2406c4330bae4d0443b88110761100e317804519ca100c69981d31a9a17e4a2144038466181402d880d036d00e619183350446150c0aa832b0a62055c2018d6d031a065492d802908ae510401c820b216a355469d8d3f1a66512c12682331a9a077c3158ce507ae267201cc5310a86115c19a81530656354476f8e6f1d2200e41268e2d0466268405088fa8073180c01c81d103a6344c76880df07ae516e02e944f80fa1f2498a544186460cd41118d6d02ae05540c680290a62150c92d845702a6517447c946506460cd411185310a86055c0aa8d6d24b6115c0c68029032a100c19590b5049a516a6b6c40306460cd411181550656055c6b6944728ba516c126818f00520e84a339459289e51046a686a31ac1513e0a9944ea8cf511c0a988f928cb51346a8545ba4ea51262a1853908e1511ea2d94471aa135b62018323066a088c2a18155065614c40ab8457074200a40c7824d24ea35b4a24945b28ce3542a2dc2070416380a6b6cd6d046e08c47184d6d8a8614e4298853f1ada51461198d86a4eb055c068440386460cd4111854302aa0cac298815728a2100ca32824b28b6496c22b94691a66349c69d8d3f00c249d41ea83d71a9a077c6725469841651a4a24545b86560c8c19a822328a2519412584030a860554298815728ce082ca2d944900520e8422b9469a8ba10cc70c82311ae5519e6998d271a5e08c41049448a8b70c8c19a82230806519c2448153041623dca2d945ca8cf436ca32c15728c71a140685461a56a01f2a2fc36b071551760aa815712fa25fc0145459a8b210c42168d3aa8b3350c2198e6288070c8c19a822302aa055c20180291aa20634701820702a623dca2c897d28b7027445d54599aa2063470182070a8614c422a8461117603546c254539d22182c034945288070c8c19a822328a238b46a885430a620e8422b8e6f1d2200e430580690806380c10385df12fe4a5c21787bf1d5e201ca29c4e908c23612201ce2d1d22182c1d08e6f0072100c76881df1a26037c448c3d7254d100e7168e9100d2182c1d08e6f07aa100c034860b02ae1f3c9a181b711223612a28c54302aa14c40ab818f00520e8422b94531aa239bc748803928a2380c0e881d31a263b4406f83ef28af17f4953545182a6081ca2854538a62150c1d08457216a08242ec897f28a634ec69f803f28ae35342fe83d521c5515e29885430742115c104897f28a634ec21694558d32350aa29c3a1086610c473183a10d3639fa85ac3a102a642d4105945192fe513e47c944d813a22fa85acd3b1a7e34bc2eb81d103a633946a6803307de17f485a544186460cd41118d510c3635543549441289735546a885cd06460cd411181550656055c699824d046651241048d2f24b634ec69f806907aa223aa24c15502ae259c4b28028a88317e42e6815502ae063c01483a11a7634fc1ea861d10d24a64a229441288f0824697544582ae055492d8d3b0bf234fc1ea81d126ce3392a21c15702aa496c69d8045009e339469483ef26a5510669f83d5091a25eaa1fc11902e102fe2af835d017d195e05081608c97192c32b85c8a87b17ac2f484c6a8771fb440054398a9a4852a1bc49d0a26) (ReplayFast.packedGroup 6 0xe8420a487f82aa054c298853f1ff2043a43bc5eb07f619be22383be8b5b168c1ca817e880716dc33440c78ef216b201cc7cf10360f32004c03900560c8c19a82230a8614c40048d510806115c737866f1a260114a238e0310ee21fc757840b08123b440638ec290ff038c2178aa690ef3a4443b8d8510fe3abc21783d117e921fe19a8153065649d4230824d10fe2a9458b809d17e921fe1ea81d91da121de74880d510ee2a941e9887990e63b0a43bc0c121b5203643984c88faf21cc757466f801200e42018e6f005635443378ed107de037c3eb92a71d211f5e2fe8e908cdf39bc337867387ae3a42337ce6f0cde380c339878525323a4487981d31c591dbe09f8e4a8ce7037c03e805d1d2119be06f80f10f8a0b94748805d07ae01f2201cd510056014c0238051288e380c6898db701be100c0a08ec30266376c3378ed1109e1efc403813f2602392c15682cd1d22493c716466f805604cc6ed81531d22017403e83dd027e3abc9808e4b055a075c2d08e2d02fe493c1c487cd0fb60992201c78724964a5c2ee8ee30976028e0a08ec2801300e405180090a7e14c40c0c04700861322004c0a306460cd41118039030200243378d0b101a340c20184330ede17640ce924b10d61a6468785fd07be1872201c009030200e41918335044619bc051880d0806340c685820b005619cc3b7819d0f861e3c3eb80a5810a035405246738a8614c41d383d308ae2fd2201c3cf007206040048323066a088c337880d08c233a406a84030ce520361058323066a088c2a18531101919ce1dc8cfe81470c8c19a822300720604004866f0416150c29886730146203622a8d0708622032407c6971a45028e0048323066a088c01c81810ce619bc105802b0146175c219846119d2021406a80a50f1e203c1d840a386460cd4111803903020024339866f041600ac3b78cff030e01440ce8d03073621dc2308ce9010a0354051487780c61f5e2308ce88147028c67546738cde150c298804708ae19cc3eb887382a61ac23ebc047041651644068e628ce714c42a1804708ae010c10584330ce61f5c6d7880d81c62a9a3ebc4330a62150c22b840917ea36ac1ea86991b651ac62d0817c8ce7054c58c8043008a0c8c19880ff17b24d44150466f8056150c19185310662339402380450086115c69d94471a5e19bc6a6869928b2078469b82a105f62f62337c5d7109e492c4358d3f07aa4d2a004c0091a7e00240c08039005619bc69380d90f12353433983dd28a919ce01580d90f12353402e807d0f0e1e1492588070ce6074c699860b09d119ce69785d90ce519be015866f0f1235342308d4307ba017403e92a70f0e16a4305924b1a66074c339d447252e34ba337c0e508c2350a004c181007200ac19183350446037c00486730cde1ac43c484611b011e2602e85cd07c617f49c146b180ba0e6c06f820b0056021435887891cd6014c0288dff1b66061c0ce80a38f7e1f0c005878f01fa028a3c4c0df07ae100a358c5cd07c617f43eb92d68cdf00ac06f820b1d1a1ac43e587d904c208a433780511b5611846bb93431c3a04cc09f86152486374c1668e408cdf150c29884570cde397a358c5cd0a86055429c85310a7e055c914924b033a4dec92d8e5f08660fbc1d646738ce621cc3c446738a8614c422a800901be082c03c803906460cd411186730d620f745fa83b908251ac602e807902aa055c75590d507c600145fa925b082519ce02e80df08625164755805321aa0012004c20b030200e40158323066a088c2a181530a620cc43398195030e176493587bf0d62203422a8009073601748e283d707ba398c75b8051055236bc1428b1317b2025c07e800a8013150c29884550bb249ac3e1878f0f7e061c06f820b00560c8c19a8223001200ac0a98aa714e622f42189459012e014400580fd1b5d002600480a510e710c4741480d8d320602358c6b10d321e2606f820b06460cd411185430a62115455346b18d62014421884bb0d3236bc0a08ea68d631a64a2c46738302082c01c8323066a088c2a181550a62055c339925b009e069c0ee84570d6210cc71e813f1b4d1ac65ec86b105f6368a358c15301fe2c62339c6971c25100e219900c8303060401c802b08061ac43b782090bb24a5c3df88790ce6345c0238e728ce708a431786730c06340c0238e5e8d630c8c19a822304521ac43c4880d0c5e21cc672934110e221e49b88d0290e7054c0228d2f01c60014247817c901b345c0228e068f13175c0158209252e1efc3e187c510f221d44088789101a35523c4c62f0ce64d044b546b180561ac43c48ce5008e011469d94471a5e175c130929724961f623c4c20b04c21f64439924b268206743b7c76f00a6011c679476f99fe01146f846b18a8614c46aa8d170416011c22b8e730cdf10cc5534403866a0cac0c0824d045200e4015866f288e100c2ec92970f7e1f0c43c87db04c208a406f8d550c5e25ac339466f866a0cac0c0824d045200e419182230a860554298815724b6115c33780df1aaa1e243178d3f0c06017433983c910362202337c04f02ae055492d8229005619bc358876f0f12082c13087d910e64d046d38133027e373c71e82cd26011e2669d83d71a7d1dbe03e87850f124a643ed8261041651140e98d4c8d633554739820b0866069c0de81cf17b2))) (q (ReplayFast.packedGroup 6 0x341c1ed885b0972347c67f861310fe18c44318d1b0b9e401a43fc00b019233a46818d0f0fb6341c1ed807319ca150c19a832302a614c41118d1308aa082c2188bf503d6105c2d686ae8fb7002c0648ce900e633dc4068ce504c208cc43f426199d201cc68781eb19d201cc67b80551a06182c0db87cd0fb6098468987cb24964e2467985ed001a054c6b281ff26a206ba6b2cce900e633dc02a8d030c1635b2064c0c91a05098610582609a4f054c0be40c98192342c060854302a614e40be85a108d1032606085430a7211a400580c919ee01d467784d709fa14e429f84f319ca203419a83231a4e08dc68b86950446344c1058aa89a4f002c0648cf700ea33bc27e85390a7e13cc06083350656349c0e382510d2a135c67283350646088c689820b17ca045c5b34d27801601d467784d709fa14e429f84f3101a2ada064c00b0c163394042880d00aa0322406c80d1a4e035406c8ce49a4f20340058d6519ca349c6ca80711a5a054c09d86b11a8d2c660aa8153005e2c648398d289acb2034005805502a6038c06f8d0719d201cc0388d0319ee33bc0be85a11a16135c6be881d25a235926beccf70c160f326b2c84710ff118468b480d801601b4035887f1aca21cc4068d3f01aa35da6b2cd651a4e038c6bd4d6581aa03746a1487f9a5a03546b4480d801601ac6be853902a605f40bd832b0a860c8c26b880d072e1694234480d801601ac6be815302f601bc006887f101a04dc6cf480d801600340a9817b0a7221fc0358d7d00da14fc279832b066a01bc125880d026e35926becd4701aa35f243fc15502a60c14087480d82aa054c06a823116f204dc08b8d2918460bfc087400b8756002c4068409001219bc040832302a60cac298853f02f605f42d2839710fe13226e9c03f0bbe374c078480d875600240058e590cde2032729ce7b1ca60f541f58e869cf7397c73583df1ccd394e7298e8c9cb3020c005466f8bd6011c1ff866e901b010c298853f1019394e1e98ebe9ba7487c1d64db38d260e5a6aecd81046238a2697c68504990eae2a1853908d2055c2a1853901a21a14233405980fa1e1c91493630759002e005800900b20eac2a185390d22119a1d5c15502ae35346878eab1d1a00b46ca83dd00ba357469782071bfe496c73583ab0f0e01f2697cd4d1a1e3aac7468d951aba0f742a1815502a614c40ab8d2f1bfe063492d845308262d1c5fa8a230052013c0d58db301fe3182697c05d07ba00b46974d5d80ba0f74016815502ae10bc735925b1bfe34be9b191c4912315d49c740fd8d3a348a04bc07d256a211a005c0591ba6343c6a680df005a34bc76a8009066a0554191832b02ae3a343018097049a063c0058ed51d1a180c68780df005a2244735409780b2374c6878d2f1daa35340ab8e53031e025c73583d71aba03446c040978c06353406f802d00120cd40aa832302ae002e1d0925b088e00a410e8051001612ec9ba8ebe801736cc6ff8207030e01741cd802d0646054c1988ed905521774142926b17b22c4c07e87bf012e002a729cd2f00b2374c76a86031a1e01746a680df005a05540ab8e29046606dc3e782e500fa0f5c7358e41a4b6079a709c02d006634ea707c48702f9374e34f80089a5f1a540044b19806200b46974265809e50d202cc00904ca1a5402c8b191a0e0f6c6814b199ba60162132c05902aa055c58c826524b6383c1f783f51cc5383e68383e719fd099658c805902a6374c6728cf31a0e081c9c483f101c61f0c68587db04ca0e240bf85a31a45374e1fa83e31d052c6602c80091632383c1fb83ef07c634fc6d5c0df0a8614e4298853f26f6397c74a8e87040e4e2443b80510f8636ac25d87db1d32098409986ff045208cc6e98e9d20023872707c0090d42348a58cc05902aa055c92d8b191b9f33fc1ea8d029b73028454e4b1982ae055492d873387de0f8c72f4671a62637ea02ccb190e6636546dc802d1b9e515c30d85430a7214c429f937b237a437c02d805700b23a5470e8d771ba619c416681ec9bfb397c6d78df09b9f00b46ca861b0a860554298815724b6114c2098dcf1bdb515c72f4dcf805a373c74185fd28b5373e0c6815502a6055c21784b914462d1c2fe8029034e013c63080ff1b55371e2df86689b7336540aa81571a7e36e42fe805d24b634ec019944e9b2b039406f8d428e672c6439980090d2a21cc6ca4db99a5e34fc6d7c05d21a936560aa81571a8e3b14743802d01be17e486f805d1bfa01f492d82e51cce21b498a4b198e66342c4398b1919fe33948358d069b17150c29c8466911f01a44474d5d810a03548324b1999ca00240aa81571ab91cce004815502ae2c643998ce519fe357692d8cf321be33ee68b86931a451cce27e800902aa055c388870b0e0a33ec92d8d5d0e6635647298e0b237a437c02d80571dda38d46c582cf0ce135766ae8e0f237a017474e4733898a1ccc6ca8e588e67131435a815702aa496c2f5832306621ccc36982a11b2b055409d81411b2a368e168812699f714c429f8e3d1cee39fc6d18e7a963313f400483a70e221c2c3828b190a6214fc67d8d1b1a46347c6d1c5e90d6a1ccc9f584c896334c94914886b262a4c94914886b1bf61c141d384fd0a6214fc2fe85ff098e14e429f8e951d3a3a8470e874b0d6a22624b5c05d079522f631892b69103) (q (ReplayFast.packedGroup 6 0x14fc0ab937b10ca397a58cc15302ae39cc4328e0690f3054c0ab8d731ad621962278219017916b62d685ff012e219474a887900564a9a43cc00907fa362a432c5ff00b608cc7d645ad812e01e40048e1d1c6201746d78de90bda086402581eb035e0a6c71a80cb8b9e032a04bc00900162034006805510f201cc0388b191756025c2d68d331c3a3724718802d0bfa434403e8e210f0a0b9494c886d0986219443b8e248b5b002c43c8073163200245d580970b5a384c016802f1a7e3554694888f0b9e13146ac45ad80160154406807d0f0a201c98d8233001601542ff880d00fa1e1440381b9055a4a6419580710a723a546ee8d6510b60f2c09c8ef109a6393c37b85ad0ea5025e0058055101a35347148ed5005a025a5d5c00b001a344c6968bab1d1934b61f18d7c9633002c43c8071001a35ec0168d2d02722c6469b4d7b901a002c43c807300121a4c750800d1af62eac9ac8e289afb0fd474183cf07de1dbc72f4d7b8bfa0f8c40692a69aa317441d64d138016003468983e317572eac1ee8eaa9a273a3469f83f507de0fdc74186951b552eae1f183e107ae3afc43b8e6a90f3512486d8695001121967148e311bf638623ebd2250e5d1dbe22390b88ce738841188d7a87fb112c963411f8082003400540e18a8614e4051c06b08d1002608f80e11d5e0ff46898e9108163b442fe84091d860f3c0aa800910164a6426187051bb63b9c388806d1b46392a004c11f014639bc0048e030bbe00fc1e7937287fb054c1fe8ec302fa03842d08eae87fb1f5c08f8079014613f420a8e9100ba39bc0048e03007e0f3c1fe90fb00fa35f4716878703fe01d4914867300150ff61fe8d8500e21dba1fec0d31aa2028c73780091c06177c01f811f079e46841fe476f8012047c0708eaf066a0c8c0a9821f0016121405d40098ede003402580088edf047c0708eaf0ede3b4420584071a263b0c0ee8eb68edf028c08f80e11d5e14c429f876f1a261024263811f01c23abc3b78d1308123b0c0ed8e4b10ca050c6db486582aa054c14f810e8faf04ec6ed476f823e01e430d80a30fae10521fec1411b6d028e0708eaf023e0ff476883fb1d86028c3858ee28147367c0708eaf023e0ffc68983fb0145047e3b788791cde047c5d58d8500d601c44324bab975638b408f88791cde1dbc00680e11d5e0cd4191832b0662030473d8ddb00da344c74883e307c23b447619379097a12ec6db8ee31d32380c11282a9050a092c1189447178d3a6625e9379066a0c8c19881dd04460a949184e7b823e03847578e7b10e63a4476183df027a3b440f08e4a9cf7344c43c8e6f02663a725d5c11f10f239bc3b7806f00ea21967488d131bb60f8473d8ec2823f1dbc4328e91073601d46ed80731b0a2eac68988791cde01540708eaf1bae354401680d325ae021454888d10f0e070c3b9811f15a121965d58d1310f239bc3b780e11d5e375c6a8802d10c92eae3b7805501c23abc29c853f00d601bc03688731b0a38b47488ddb1d8613cc30584d709862eac573881d018a498243cc76f10f201bc689803300e6361406c8e911d3201540708eaf00fa1e1494c925f1dbe3b142fe86991da13b163b788791d2201cc6c28e9900de472c68948799d321dbc7628d13006621960708eaf1c5a344c748887900aa182c09d8ddb00e2361406c946110c93b167168e990ede038475783350a720cac29f806b00da21cc6c2824b1d22376c76184f30462135c61a4eb7828a392a74cce9107a63b0c3ebc0e10fad1dbe004876f1d21375e0268449258d1dbe3b78ed101c23abc72c84491cde0f540708eaf1cb2112473784290ede3b446eb93491a25375e2e885fd0066375c1d64e59866a0c8c0a98157016e02ec025821e9baf0174405929922011dbe3b78dd71a251dbe0048e591b6e3a6471681d70edd3a6619a8009064639646db8e99043e380c0708eaf00b619cc4058807108e514c76f4e9983ba1dba72cc33502aa0c8c0a980491cb2087c0d0810e9cb3054c0ab80b48ce7038475793791cde00cc0a980bb085219cc94f4dd7866a0c8c0a9815703be002c10f8041016916b60a985ac9afb177c01f87c18f824a5a070cd7d01c2354423983350646087c6cac54302a614c40ab80bb016a01342284d7d81c23544239854302aa14c40ab804b1bae35f474c8dda9afb11cc2a1853908d201ac6898d951cb238b47488d7d01ca401402a807d005e3a7609d8db7097a3b0a74cce911afa39647168071251636126cac0e11aa2012c23985310a8636526bece991af939ee25e8e7a9d333a441ed81df1da1396623985430a72396403984689cf704cc6db4e5981c235440ab804b08e614c42a181551baf496c6cac451258d038604a8dd71b0a36540708e2d00e6002a6cace591afb35f468940e19cb2344c02d802d01c2365403e4e599bae361404a806b0011375e060847321b5367e2628db69b2b1e1494c90f31d2135f61ee8e909adb15d40ba4d659bba04ec7624d1f8aa60d3c3974d1ba3c20e2a677c5050232375a407c15302f509862ba93c323ba4a2207ec3dd21a1032600580c919d201cc13080fd00aa20346898ce50416203c67b84b91a2d03f607e826090ff150c29c86910fb71a7c23344b984664d6c4234261801603246748d0300e633dc305807119de3394406801b1a1e09841198d170fb6) (ReplayFast.packedGroup 6 0x35740b986d5022213d232bc5510cad35a62a8838b23fe195a6b2d0b923e60872085c10b02d935761bc87449ab30d3c2a987a923c6057c9f790d69aab06f47f14d498ae240c26a3c41d090e11b2159c57523be228c0b982b30e891cce2a887329a6f15b42c44d33a20e114a696c26f19d534a60e0867f2425345e2b5854d0b11344e6a48d470a89342e2ab84870b4d340e93c817299ff123c236852d0b4d33ee2b9811902e533de2c4926f0e8911961c0846499e7147428d836d0db64f2c3a24cef865e0c7c0d0821e99d709341288087275533a61ac9173054521ce2a98160820333a41bf810110e632a4340848f0d5533a61bf88730eba32a25d5c41d090e115258cc11702dd04061bf887319522b7431d8b19194a04042a3855b0ab22d04655809d069e1e6e0b084998f62228439742bf891e169a080c37f10e632a4247837f020221cc654857b0eba05de28885a682030dfc4398ca90af60e146158b9f15ba03141c18c7f06ca329c2b9812102ea1edc3d087ed24422eac3ae91e90b4e1b5427e84e109ca12640bd889702b205dc0a4814b057e09a4017810121e64a643cd4bab86fe21cc2478ca896330dfc4398ca90af61074243887f8d02119a43cc66721e121ce1bf900e8f0f122499e4733813a0582339c2a102064b0a338c1a103d918de0258219035d14fe2f488bc858317f401985d10a0e4e649b942bf85820c4415f40ef81de4cfa268c55d0987107486743fd89864ddc91641578a1e14342838cc480b305540ab805884930a140cf40e1807e4d32064d2ad036d015624292f880071ccc070800309a2341c1248ce900aa342c06480091a1e0fc4681841700c617f48f983c9217633fa124c00301c203240048249001a0ff400180e10492340c02a8d0b00e633dc0048d0707b221f467d424980aa000c0708d0b01924b7411484d11a0e092467b8d0307b2032a124c4d10492362a268c0550006038468580c90012054c22583fd1bae02ec015804b1a0633fc0ff8cf307a643d208fc11f1d0e3a0c1f28e5e823f047c73383d91cc5047e1e983d11d4d0386004811f01c219c400540e180fe0154070800b101a0cac037833500d6092c31b84d10a7214fc03684f300123574339903d1b9208c46b446739ca619bc33983db07e23a1a31bc5390a7e01b42798ab3156e33bc54444d181c2002c00486910f0d038608f80e10105015e2ef805681c3047c00483fd01c1015643984d10006015431b8009019247cc6e78cff0ba2340c2fe85430a72341c93888692532119c23490f3049233da268c05509a221cc070463790e61ccc0018d0f00aa150c29c80a309a34d2400540cb80d2032a02bc03f09a101561e787330006002402a86370192340c6878cf700d2015c6eb869519fe4c1c68b4057800618dc39980c90012015c2094637881218dc070800a8c6f18dc004405580120154037800b0c6f01043384055879e1ccc001800902a603246818d0f0bfa01546eb844b0ce233fc05d804b262a07fc679886b24961f6a02acd0f1a0617f40c783cf001205540a9815708260e84026844f005202f402a84bd03fe08646758cf3007618da40bd34903c51f6e01f85df252d1e1e2a1853900d611c2399c87f001119c60a98157016a16b632f80b68493055c124807301a1139e00e92be89a30eb490f92968007002400184d10a8614e43ed44d180121a4400140cb8c164a1201ec5df0079025e07f815a8007002404b8003079e47cc3998003012e00241e791f31cd60f5c7464059831a012c01440038006025c0658e6b006600240a981571d1a01742688dff0432012c05e84e708520162268c05d019639ac019800902a6177c2d680e501b23aac6c0844b08c202ec76a81ff0c06134494b45ad8bbe017401991ce89cf03941fe8eaa8197002402bc04d089e4b1a003c5ff0c39000e04b80790012000c003802b006600c4017805708e60394065844f1bfa369c2f68219035e50d414c8e770e1a38f2065c15302ae02f410c8df11b3247cc25e841680af21e4004400780f200240a981570b5a015c05b83fd016a032c0ff82191026001c27340cb8852354406540578b5a0394338878700fa015402b467181ca00242a181530a7214c429f81572452492c3388ded252210a405e81ff0432213ca2b937a8ce3039423980790012150c0a985390a6214fc0ab844f23e602f420b84bb03fe0864427937b1c1601742fe85cf00fa1f2493845ad80120034026804b102e16b421486712452354472f80cb1be221960728dae902f012c00680790a8614e4298853f03fe19c4925884f26f6515c06c80e51ad61184273467180ae1e1c40b807d01b2039440a8d7708c23a0a02bc15700ba016c02b8e1d1aee092406845ad82a602ea003c779109d000e04b80030012054c07285ad00ba17f40038eb308960ff405d802b009607fc703863789a2213a003c5fd0012054c00380cb258e02ec015804d009607fc6f885d321c5001e2fe805d000e37ea2d6c00902a63a54741844b07fa375c05d802b0096397c0ff8df51bf649444274003812e16b40c7800328ae3a542fc8671001205540ab8e5f07420134014886500aa18da43cd2c70197112c2278e628007063c004815502ae00040158003006600c40178b1910ca419443c807300520e846fe8da7043250d40658e7690cb150c0a985390a62))))) (q (q (q (ReplayFast.packedGroup 6 0x4c948ee9214a1a31ec4868548b86ea0ddc5e1548986fe1d7c9565487a3fe0e2a681c5731a05521696e800d2591520e1978293043d52068a58396a8fb0df4a3e41ab86b206ac9cc547f989a51dc5bd547d8eca0e5aa3dc65d274d51e62c087530ea21a1c37354778aea0de413682df289249d636a811124e9057604e815ca8eb0d3c39954738cd64fd2a38c6db112151ae1a791ec8e2722a43be82f50e2519ce3398182a18318ec39446738ce60e3486053db989a30941308b7aa18319cc194832706b2430231cd3cf0c721722860c1a1218119ce3398182a4e30de42ba927127e919ce182946b031e19cc0f98359072e06840de91fd037e05f49ed89ef12ae1d7c1308a68a8df1b6c64c546d87aa3d92a35c67328af1a1490953ed86f24fb2a24c26d05b9508603d850f02951bb63db807b0a1e1bb2339c67303054f7604a94208ce70c14339479b869e154c3cd50d191421cc22d6c5ad043919ce0c1835921a206849ee81a106b20e5c33981ed02fa512415081650d3a0882a24c1a10ce6515c0f646738342063c1ac806f2892490c2dd817d27b647f41978672a8d3123423554678a5214b423854658d46518634b846aa1a30d641cb81a103ca05f40d0835928ae4342a2ec06d024d516e31085c8a8af1a7467754558c56020aa29d28f25ba088aa27c57d08cd512e197821ca89306849c1c359008601049c14ee38afa3b8aa23c66b08d5511630786f4a887003c06854418ae60de46a4812124e150fe1bb93b6a86b1fa43d3542d883610e2a10c77f10e550768a4909702723e129edc0ad27b54fbe038928ea7db07cc1259213018219ac9d5d3ab1ad94fae308824ca7bb09b4150810d02f94f6e1ac8165014e3eb415050c1854243048fe53d783da079403792d88c5b01bc31653b38ebe0e5a9d5d1dd27e94e9633587429c2715947094de98cb237a29ccc0ad04394e3e08b82bca7131a046f85383a3fa0cbc150537b86020d649bac1a104da434273dc5611cf54d062be83830dde4d029b9c57525114dc62a784310e5d4d8e93e84f2a6b70e040f9835903420c040de821f24261a440f24e2d86ce38b298dc0fb26354d4613780ed05414d3619782a8a6970d0c39653418d021d52983c1c10c424c1c127532596d23abc5e853219bfa0ce298dc09502b508ee11d8742a6271b543358748a61b06841105307a61607aa96fc1fb0c713b8e77184f2a5af47dc93952bf834e0a8295ac1a7054d4ab634091c4a54f16049c2529f8cb643c2948c3410e654a162c0887ea4f3399c4565215a42a2f9a696c327065e34b293acd5d24e347740b947999aba1e640b9526183263eb28e7c36d239d49169fa92451ad9497e219912aa4a30c9c15052318e4a07dc19c521f8cd603042be9384a42b4f0c5b44eaf8aea3aba8e7c89511420acc73351cb891a105a778c0b31de147162c08752a37b068431d86c319d1468631d872aa32b154c397431784ce116211dc31704760aea8b9c37502e9441e8f1872ea1d7033c875510182aa09bc8f750f58aa60d3c87a815ea1f70424a104e53818a0dd472950f5a422435a86dc1ab2591435696e800d25b5434608682a0a17b0ecca1b4dfd86b208446fe45f58c4a06b42fa50bb820604240145073a3c205ba835c55d1d1941961b582fd1a3633ea81ec6c320630d6c96f429186b20cbc148821ca01b04740a44ed5865e0c8419a8ed4a00f0cbc19082a2a00b0e8c2384ffb993204645cc4ff9930a261c2e44639884618e27d6c26f00512fc65f88259185d38662ae83b31c32131a24cc34d0aa612647034ef18aca05b2776c6c305511bb63d0814a8dcf1bb43734ee78aba1142771c53b08cd3b7e20f842103f9365629885431b2a115276cc04d08313b5690490bd06713b4612d825d17a13b0e1b48ec29d8b06840f34ec386ce309275fc10d05513ade13883389d670e842074eaf818a05d22fac3b70da217d274ec5b10b5e1be2112c225055121d62b0816c8f8721d43e14e998746119a147c359051d3a5668d92889d231aec2e44e8d87661142741c08d03f90a3e10f828f067139ee086816c8dcf1b9c2e44e258aba389273bc507029539ce0e982209cdf12140e64e6b86ce4802733c7810715397e86b80fb0d861332729c57302e9393e1b581749c971ea43994e3d890a4a3271ac35f0166088a718c0b31ff52c660628b189c5b0bcc1c54e29834233bc1504e25876606ea710c1210ae605ca70ec3590342465270cc53b08a1384e1ac810d016605b2705c1a903d9381e2a994169c07376c3534dff83521722112c32f044937f60b282a09beb19dc33e85c89be312343564ded8afa11b26f4c359035a37760f9821e9bb719e433f85c8878f1c741e34cff8af233fa160c3d505810ff630583fc9baf0f6c4474dcf8bfe221a6e4c34527ad34ce2fe927099730f9c65c45dd883a34ca124c5dd049136de02e91009b5715cca1f4da78ac650b26d1c3472429367e1ac93b29b3301c409444e9807e43d224dc06109d109ae1cf849a8317062c13546578696195a6aec5751ab935261b98d489a8f15e46a34d8b8af2342a439c34f10e52eae2ab8baa9b0b00fc94f4d8180d24c826bec06d1f7521661a693dc8b5713b42d5463780ce216214ac5ed0c6d03be14a80ee9af70d5c9f64d778ace4f6a202c405261935ce02992309ad70de48ef88a30aea) (ReplayFast.packedGroup 6 0x8ee134823aaa471b6c38a5521a402480a456c34f114e22b41218e66aa3f06340c781e4aa3b1ba417052d5823a4b5211dc71d0dba08eaa8dc36d2a330be41c555178cb61cd2a8ac7fd11464eda9e0c6dd2781369e1d083a3299a369a7f1c0c11fc5094e0f2825303d5544e2b98cdea7830dcc177826902a215d46ae88910ff222a406081ef0fda4f0412555118cd60932a87c6b50de954361bd950b86060e5aa84c04b03c50c6e3f1831aaa0f1eac3f1828b0d8654162af873884ab06f412a55018d1e0932a02c381037a0c0ca8087bb115635749fa86d50cd65012a80c30306f215d46b6817301820444a808464aa070dc43f491df057205bc0d880c1049554061978d54a7b71a14a0851eda7b61eaa121c34f23d90236121808ca9ff080422c4253808a094a96ac3730dc64b546a454fd8f62228440454fb8ebe04baa7cd1df11461e641979244a9ef07cc90788a70f6a4912a7ac63b039953ce3d98808a9e31ec44509202a9df154ca6c9202a9db154c6d154eb8ffe53a2a73c49d29cd53a61b3838aa41f0d3c2a987a923c6483a922c3792489539e36a84f4a9cb09a445388a90fc21fb43be828b057a04dc38a54e38086043a710c3711c41538644a8808a41f21cc907872ea39b47349e151ed8f52478c8f6828321ad4efe0908573057a4efc0b954df8bc61b4aa6ec1ef08b1536e1be8396a9b3227c3bf8da2a9af154c8f350d18aa60d3c8688872a9ab0e941d084c6a9a7012c02482a0a8df534ca378ca0a9a71b743708cdea9a31b5415e549da93a1ff2084c1090305533e00b800d01715336011801501690ace1b982b30f4d532e2ba837902e553261ae86cf0abe1cf2a63c0c108d535b61bc8d6c8213526c08454c58aba115c29d84cea9874c0494a54c1871652fe8f09372a70b1a149c254bd822205c2a3bc51d09c10816102872a854f179c2f182a6a6c715f49b141098212060a9e8c11d022e2eea084c30502114bce33580c1049d3f8e342824e8b7f16fc2db86f897e3144c24e8849876648da084c109030519ce9dc87b4821319cc0be8bf106fa0d6c1cb810917820e2442493d119c519ce0be810904da40c45f8817d02a60d6c1be81090ce63f8c136933b072e4c9434b92f30da2376c95b818d03c93f8e13686b51fc63ada339cbf106fa4c1c084817d06b64c949798672a60f06440c7824ca5e7255c9e88a688ce705f41ad932517e204241be86c328ee0d345f8835b02a609b499d86731cf6043436886cb012a0a8498394bd032a18ec979547797e219cc5b48c0f27a306f4a3b51dd838e4f44038824e82132fc41be817d06b60e5c0848c9f17820dc41c4884919c615d436e937323ba1d12a52c423219d4ad62bf875485274efc15c410997e205f4149868506b64c94a5f8bf106fa04240c992b482130d6c99294bf17e20df40a9933b054a0a8c0848103031a06a4a5e81f9005206fc875824e85272fc43428292a6d34fd41bc857526d10a4e0be835b264a52fc3398bf106fa0e5ca528193065e09c413782931cf633ac02081ed0d3a189c96f9306a94b05f41ad9325297e0434a5254bf92ae29a4a5dc26113dd52960be835b264a19cca5d94a5054206540c694b517e20df40a9933b0d860d34a5e94bf25e707bc39592f3041d529604a809f02da1594a5254bf97e205f41be835b02a64ceca5a82a1031a19cc31d86cb260f0d6c2e48e7b0c424c1c24486a8a97b0d6c0a98eb7049a07042e454bb96d22f9c1308c0ea56b0cbc137825121d6042495a54b98382093a99dc72526753f8e12082de847f08fc7f154b7893a144c2ae83b3098d52ae45194730e3a0dc40a891df114635b415a80c108b207bc12842b586e615d46ae82b502e53ade3918eb6a4b3012402582a6896b157492c408d811a12d287dc56506b643ea6f8c62b1be12fc65f8830503053f963708fe4a923127426784cb0a2647ca95fc83109b941061ad8109257d2fc65f890410eca5242a53c6cf206151fe3db93db8f4205225f8c67317e14106339949120821d7c5f85215831a064c1514a41948229140145041a082060a3ccc57506f21e62820c673242a4f6c82094ab18194106136867302fa0d6ca5394b704b226944d4947f1cf60d6c0a98165296a0a840e990411bea42cc3918338a083107424484670d5214dc82054b7883a12243398bd116d2303ca4580c51d5e22443dd86db1156301c9fa857d0cd6119aa53c26d294e09645bd8c4d187e0de42ba93d9112a1e668ef88a30f31529e136817d06b619cc5e88b69181e522c0628eaf11221eec36d88ab180e4fd43358e7b0afa0d6c0b290d50542012c05c808b08e14f6ea5393daa42b0d941bd921504b24f6aa5ac2a10be20a92a59c5810d0252c620e848908cd52be36a84faa92319cca488bf09da3108c3344bf19da22fc2a56d1df1b5537fe0869031054e09c46ff54ab84b2312a0a3c7b70f42051aa54c1e503da01bc9214edf9dbe0ce2a48c17d29220d6c992839706f619cca53d48b04b24852a52ccd9192609845da5041a0820ce2a48c17d06b652441cb54a38ac6196c39e54a1a76e22ac3dd8cfaa93f1c7c268549d91463572a4dc765017d526631581eaa92f031c0cd549580e2049a11dc36f11461fa411d8458a9270134973549186fe0dec9ed548fa3d6435aa46c37f25594ece30b86f4a64b0dfc9d95215981e)) (q (ReplayFast.packedGroup 6 0x33a40d6956d04e240c40be5321831a57c286dc359043e436c11146358ace1cf2046d321054e19dc33e86850d361a4cac794c9011a118c2c1876b06a20e3c9cf86351b2a3b9c1dd9336a73f1b44365956ca66f3adcab65321854e1a4cac78583299257327a3c36d078d0a9e1538f47214e1a8c3384f47854e429c7a3869d0ce13d1e15390a723a2160cafc958f0ed605f41c7835902a639ec7a394832641474629b854108cd3d1e0868e1c854f429c15384890d46160c0be91d11cf518d6af48e7b20050a9e853958f0b060a9c7a3817d0d5239ec31a86cf0cb657a231ace7b019a033c354863b00061dac1c793070c6a474420e95fd0766104a8e8d2db009607b231ace7b0ac204341ad863523e613241d28533094200a487d91d08c6b3acc31a4f478b060a9c7a3817c9507152c2a68a829e8f1aa408685611cf64354227841d08ce104c299857d0a321322153c5832b1e429c34e94c90ed60e3c153841d0aba1e1c7739433010e0ef41d992e7021a3d1c06795b921753d1e2c1876b071e030423392dd0afa01c403995b7266e14349cf8f4721194e7e9cf854b15322be456c944116014e7ea5695fe9e8f11ec0728f511e723d1c9cf8f66854f160cac7869d29921dac1c78351214e580c96f817d260e043473d82a72bd24b6c365801529a6172419793eaac07160c86a960182fa39ee1ad8e7aabff2a34a178a9aabfb513c28c426f894209ba098c4a1026157ee2a6854914f956fe03d814a9f5b0fbc8ae4635883256fc1dc87250c6a3eb26b4c34b1ad157e632e94c8abef236423a88d2abeb0e942e185bb0dea13eaaf9c34102c157b6af6916b07ae4612846cf75211a04cc82b55f18322087aaf7c3d51ecd57b61f183ef22a557ae57a847515d957a692c92daabcf18ec00155e594f229cc12b8a74979b096c5e655e386f23642af0c209040e3f52ac9d593150d577e7ba80df1fa15776a178ad2abb7188492155d98bc6179c15155d781c63c32aeac3050ed5574e912872caba31b8484a4f059e0a038c7a755cf86ee0dcc5b8548386b2520aae6c3950ed5572e7858f7908663d6aacdc5292b3533de2b68cf6a4c3158c2284dc78b62371a85dc35b24c20a94151818d217557262b28450a95b15bc6c8858906f20dc442894ad1939571e1ba959eab8b571454355b98d961a74310862725be56e2adec18d2b79571653886571525493692688c104ae22ea926c25d04b625928e8c46723a214ec29686690da2133a137c26f2499100e2d78402a83715bca0d8170ab871b4415155c18a96152457955bf88320ecc1db8668896f003c00680d0895712dc255525fa4be44faadec18f03c551668bc919d07c63dd2004d459001148d62b79234963f0d0419f8343163d48f691e8172ab3f15bca0d8172ab335664acf55bb865e0c8415455b98b924c1cab655b780e201cca2455b58b060612ad9cab504ae2a9aad8c54b0a922edaad7c54b269556b612c8c2cab57152c2a48cb0ab5311ec66055a7a3be4a22ad2c35b02a63eb69048fad0671568e3fd858aab43036406e8f74ab3f2d845b98259151d567632f8e31891238c2acdc52d08cd5666acc8b5b04b62a1aaccc25704ba2a22acbc02d01be1e22acac3751b21564e9ec8a98ab2311ec23c8c32ab1f1d7c807558d8d02160403580291d321234041558b8a7611c2ac4c6cb099d561e3fd858cab0b0cfc1a18aacab07142c03d847b07f156062b584dc959f0bd4567423986ea054411c557f86ea33eaa3bd477101155062af92870e710a4e1bc8117052546561a787a923c621cc8ca80952a8155f69c782692aa21faaabdc507023251fc67d54d78d8e535aabcc7a70fbe0d1c07f8da30516151c361873885270a4c9b94239a3be1fa422c816f04720ae2161c3390586092a100c2010ed9542e1aa950aa7a307140f54ffba7a23feaabbc3712aad55d617a814a8be317c436951c587064712ab6c7552ada1722a21c06b2886020aab9c075248555c66b981af0bda11429ccc1a3273103ce16a80f29f3f3c2c7e881411f3d55be00f801901a13a468fb8e910a8955b6273802301a155ae230840e81e703cc35e8278a77f0dc49df4ef186be3bc2a81c1172a05042e2b0835f015a042aab4c07524813abe1bb8eaea9f30e04a7c5567a3be33eaab2c117028f051c0b95563867a0a2aab0c57d1ad5557e0a984d0aabb0d0c397423b914608ec2928f8aaab7158486754cfa99e4d22115c22b057155660229294aaaf1edc3f6938eaaab143c0a65553a6e61edc3f686dd271d55460f883450ed9553e2a78808aa9b0d24363872aaa97197c71a538f84d20bb49c7554986921cc2aa3c37929415486176828aa4eb0e040de83790aea355493a82dea9d30be4a90487986c221e2a1dc26906ce53a4a1d82baa67b118499e5545834a0792a2dc62728b51d56010801b01a11a2e1c185810d161a1c3aa554385da0af2aa0c63b04414036283900caa7f1ae4369521ba436368a3d7c2690f5d1a2e2c085c90dce1a2c3aa46bf8d7e129413c54f786fa0d4ca7b54c186f25302a9ec27505bd54ee0de838127d90a2613482889e8314a47a05539837a0e049095537aa66038c0728f10aa6b40a406c8f7eaa673f5c06f8f7eaa631c8c13b8338aa5f007c00880b6aa5b477c4519244aa570d4c32e87652a53157c91555278cd61d02a92c33d2a35) (q (ReplayFast.packedGroup 6 0x1a47425649849a2212b23c2df1109590638387051c8d4c2643481db03a2077c4438e491c563a3c98481df03a2076c43488871c563a3c06581df1db63a3c0e88e2b0e461c841198ed725960ab4906563f8e4a1c8c0c683a10be61722b1dc70d0e2258eab1cce572c821bfc72384bb1ca9221eb1c963f110e59162fe85ff1c3d221e44393151ce21a4c740563f8e4a1c8c0c683a10be61724309963f2c871c44b20c7051cad58feb1f8e471cae12ec37f8e54ac7f1c34b1dd63b2c7b1c1c765563b89761c1c77b5639ac72390c74b8dfb0e1a1c447308e9b09763a2ab1cc5fd2c723944443870d1dc23bbcb1d8e7509761c44763563b8ba234cc75a86a11de958e62fe8dfb0c3a173cb1c887d1c3558e643e96389c9b39343378e44ac73385c71b87110976389a6bfce27268635fab1bce8f1cda0f5c68856358ba2173c73c56338c16126c42f87daa6070d5c981562f80c208c40644faf84123ebab15c5ef23c91856306861503cd03262ff80c890bb0db42a5885ca4af045c94482ed28fd1e4620e92568b5358acb178f72814b010c94a4037806e081c052878f0f2216a43e2926a8f1f126c052878f0f9958c6b188f8502863cbab18c145027e4172b12d6252306456c1f2918ea0c709fc1409062ac5f456c1f6918e8f2b08dc30281b70f2a42dab16c13d1e7958aeb158f8507ae45bab15c3d307c23d8a955c0690466211c955825eac4b58948b783d1234958961ec9624ac530504824562780b601f295dc60b257558968b483d32305588e94c83ccac43157422b561fa4f24f32b0ec555098d586e29d852d098d586608784ccabf715dc9d855e58a66169a153c351054e0e5aa40c353290153d61948396a94714342c6534f822e0dc4acf53038ece1ce2930c55b02d947962aa851123c948161ac81a1044943c62a98585244a435a874c8530f52478c4398d1f012a53d23c9c7250f254326a35934f02e534de13492d490bb0d0c69b8cf710a621748f1878121534d2c381838a911b22349a54d2d84e2376c6964a838a121632539c5831a4e1342366c3570eca4a7a100c201091257ea100d5fb1506196c541854d040229e41ab95fb0eca43c2100ca832bf615343668a7304ae29d432d82010c42224a366c54d2bf610743668a830e3e151c85486670d9e06ec53b83b3095e12ec19e8a7b0a123a9c2a28581150a163e2c692812a35080636695fb1506196c2a68547116622bc2c7820109760ecc53d8509233e53245398d7304fb082400242018a9a57ec2a38a83116622bc32d858f076629ec1de83bb299229dc36694a321521cd418f833b06420d5c8748a730eae29e40028a850a12080436a92050b924324538866b27ea49bc2c6420186da0be4290851f0a364f3445388a90efa1c5413e82008b1f49840e6858f0a76108494384cf21524c0a366d61908e6153454188af116657ec2a395e50b021b32af2d61908e6153445788b3150657ec2a38a850cb606ec1dd8a712bca1b342be86db14fd1b3620e86cd08cd579654288af11662244060846b1bea1a1436494a321520d5caf2561988e61534afd841d0cfa119c23585810afa03045388a8528e229fa366c41d0e3e196c33b81bb250e0eeca518df5063e0c8c74892048c9f193c86446618cc21b3439e561786f24edaa8cc33d2a3158562b584ff0b11584e1a3815ea8731b6c272530786ee33da0aec55102b90b0602e82c0849300ec12452df868e50e2344c68925bd0cd619a80030c760c8c1114ceba60e33aab08c57d08d150662ba94188ff30dcc3fc4e0b8682382aa98c1552a615656b0889b52b2a258ab08d33706f2583e1bb892ca66f15b499b8588ab4f569c428560b928a551c51454879eba0f9c7c05347869a1cb290ac54b0a9a2472883c343220d382ea4381609bfb228c77448818fa6083a220c56d0ade15ac5df408d8b06060c801835b088219dc33e86850d361a5c3498881011a160c6fe841d0aca5724a1984bb268e48546ff4dfd872a0d6c0a9838f1c1609b473d810d2062582ca5a86cb264237f42e483390746583629b8468ac170d6c73d810d2062534ca5a81eb0d9602e401192b69c170d6c0a9838f03d6490c705801709ce3adc33881fcac130314aca56078ada15bc54d5605a4224f62b01c36b19f557fe03a8fbaabfb0cbc6ac5173818a45ca220c58311024d1cafe808d02fa19c40f681a708d6123428c8e7b0afa110423855fd811a5192af8c0d901aa037478548818b0622040be55ef90a6162a440c8810d360234246848928ce562caf4c10d2b7239eaa30c57d09e52206a308881201e0e5433855cda6da0a82a30c08d28c13bfe07280e31dfd568e00b800d0169520e91e858a9103429c046958f0b06520c34994c90ed60d44342869b0d2e1a4c0be8d27071e15840868e7b21663adc44095a3083a50ccae483bb1bea06340c982a0ab4749f4adc4881910210641d983b9076e02e40108df4a90702342c1817d0ac2043473d94832b461224adc958b8a66562aadcc4cb09921b44adbc04d077d568e046846aab43142c2808ae69e375684ad180e51e3518e62e481f70c71568ead09022a95b3d74af78f80a9070234a3453eb8d4211aa9dec53b0a5a132a9cfd5a311554cde9de885099d315b49e642a7864e0c74151401f803e004405c408d8b060a9c34986850cfa19dc046939f214e) (ReplayFast.packedGroup 6 0x1bfc3c7408780b60a540438ee124b6373c076886d1b760b94017807c90c3120c01693432c7e17fc02d81b903b61c8c38f86131ace4c8c6fc8d7f10c2373c37f8d831b1e0a542f88d5a9b1f1c8c38f85f11dc9360e2f987250e3e0a6c0d08ee51ab6113c3344861805a076c02d88611acd35fe02d8df9055a363c75c8d5f01ca01f40178dc105320a5402f8dcf10d24a6495d84d3023a37446f14d67ac7e184c391871f1d3e1bfc74d8d2b853617c2241c05b108e00b49a1848310d234ac6b384611af1359e016805b10c2120a695cfe91d2d120e02d88472c7e17cc029802d03b6077403187250e461c7c6e784830c263b8443b84471d8e19a43858ec50f1f17c477744839b9e4d0c3c784830d2a017a3c7c6192c7d120e37f963f0c3211846c684c50976359c0a08d7e84c70e5437d402d8f1e076c0ee80631a2238ac02d87230e4234ac75680e51b06098c76b8e8f25964d641568033005a00bc9068e6d1a9e36d476d8087056e4cbc6ec42638e3e1c843028233108e098c3e683891066120c2c1876b1db9360e0ed81dd1c561e3c69585412c1934ae747887d2516375476b478f83b60774031878f2c6d1ac60b286b08f1f0f3c0ed81dd00c63444715805b0be658fc85c85f708523a3c1f083dd1d823ab425e88670ede353c6958ed30416037c3c78d830972118476b4e17a13621dc1114dd588c2360a6e8c07124b931562768d9883b7076c03181ea8c133a3c031807d2c6e0f8409f8c551d81179e0a28ec083b718840ed43cb8db63bf21d7c5a51d51076e0c685e70c1237541d780630e4a1c8cb1f85c903b6398401983cb07d23a143518ea287971c8c39083cb0de613b470b43cb9c3e016c196833305be3a7c96082b10f9e2774172814500fa3a2c07284071d09076e196833303b60f5c1e582df0c560bd44ee43cb83b60f5c39187210de61bd426984ed055a38e496292ba83b71c8c3908e1b0c160f2c73e86f30dea134c27682ad03b6493c9bb896a8797386c305832d06661b5496082b105be1f3c40d872113f6017436d8e8107960f743518e648c1337446ea83af00c6344468286092c7e4c24680460999f2182c0348337065a1c84199860f0c1a0b7c690824d1a32182415882330f9e27a440d9268a6130e9c6828cf90e461c849848d21218a59440ed50c58c1601a439187210de6431437a53099a0a33e415892cb1a0a0f4468486a31a49428e1f1805d10c1395e2e88e5187de4d52726c1411b4134ae016802f1a5539163888d0c9c7305147134e17828a3a2a6eacdd51c7e58fc6e886211c91375603181eb00c633f472183d71c2e375443e8e509bab1a5c72e4dd180c6186c0f54dcd87c60fbc7304dbda532205262ac4bd1b690ebe03181eb0c420eba4f4cc230db630a2443ce8107ae34921d7c18d06660cb416e806303d6179c03387250e4658fc2e481eb0a6e14f427d8333065a0b7431583af13d2221c6908e9f07ae39f2443c721110e0ac415b8dcc93d333e470f83d71c35221e4fd86db13d10ebe29b853d09f60ccc19682dd0e4227745148a390dc6395c71c82af1bc5076e0ed8d0d1d160f5c73441db83b634041f08e6083b70f4c1f68d0480cf1c8c390944480c707440ed806300ce221c1d78c549b0f428c73483e71d510ebe1d78333065a0b7429b87210a7a13cc37b43af808a0c941998d870be612ec25e82a5035e0ebc72193091ba90ebe6c384bd09760f3c19b832507b636f47268e450c760eba6dec70d1b7a04d46f04d879b0e0f546e88e3f0e1a39e409a8da9897e36a26c3ce431baa04d46d6870d097e3a6a62ac88700ce018c1e781db03a2361c62a93a32ab21c1c721555987aa1c1c71f53a39d3e0f5473e4c558a6e14f427d8045064a0ccc2f983bf097612f415281af1de2315472b8de3026a370262ac32506660a9419682dd0e0e385c6e68e431b4a0adc26d8c5501fe2cf2984c1351b59361e6c396431d15428e1f583f11cc941be72e87071df9391e24a86fb0d4d221e022888700c5372e6e583db07ce39826e5ce8507aa39926c3c3df2c7a391a443c3cf25290ebe433822280cf018c03383cf2ab1019e0ef81d11c56076c7248dd9055e0cb419b804500c60f3c747833305ba1ddc999824b1b0608c45b887cf1036182c03493a280c7077c0318e8f00c6077c98481d11fd238aa031d3092532201c0ed806300ce0ebc8798dd4875f17fc91690f31c85019e0e8806326124a646e596451c3e019c1e4406383a25914984880700c60ebc9a181b7037208a44439299100e211c0dc82ad036e08a49a185410e4614dc29787210a7a41bc37e8613110a361a837c4d3079622146bc4887855a076c44388851ae1221e98488070c1222146c743af80c6074498492990792387a031d647000207440ed9309110e21ac914880700c601a4b2683af2ad608cc74b86132c7e39842308d512c9610a4851906f1d26350410c930aaad706d41568884875f0cdc196824d0c2658fc1d78e6080c70744b2381df26124a6419b832d2c9e093403680450106184cb1f8e1f00c635bc39187212ad6594627686f2ac9f387c0318d6f2c9e220ab23c1d103b64c2494c88072c8e593470f80631add59369a180691af1591eb2696470452594403481b505623a7ab28c333065a0b7c70f812b2c9f134c1e2564786660cb4b23564d9c8601a470b564b9c46)))) (q (q (ReplayFast.packedGroup 6 0x11cc2a983a10f52478c4398d1f012a18ec0e68d3310a2144c3c788a3147e566c335884b0d022942699c4fd1a57144c43f4d218a2e171a383ca450aba1c1a43fc87f0b1134761b6838a8b8f171c1d081590e4e16cc01380150b861dbc47181090da6586268bc8e30212273a67cc5950b3a47da2e3c3a10b8e33e468b45c788e60e8420885690ade15b44b184730b8e009c00a83a300465634234487f8ada15ac2b48473074621fc52e4d178aa63436286858899fb0d3c3d491e326e221ca43bc8b908f2252a388c71110ee28b44698cfd08e611e430b8a2299fb21dc51694a30e220e8467cc8530f52478c72f946a99e310bc216879a99db484468f48778e221dbe1d083a50aaa1dbc26488618d8603ec87a476f87420e94b0e4711869e056400a802309fa1c44511876f11a602dc04e87330f521ec442988a11a2e347c51685a307423f1c21685a11fad1f26390857b23ed1e3e1d083a50f52478ca3590d701f61e1636184ce8edf13f43888a230f0a0d3c2a98a290a2228b43b785888f0b0e8c2b487850f9228a42888a2d0ada1e3a3e4c569074615c43c7c87f14711e163888a230f0a11cc1a7858d0edf214c3d4873311a51c46388876f0f1e25123e0c72109a11e3e2b7848714591dbe3838557145a15bc4a247118ede11cc2d0871114591e162d08a2c8edf154c1d087070aae28b487485888b2f167c2cb86b08e230e842c690f110a61b0c3d491e328d621cc68f80fb012a1c2e31d94c48e0f0e8c1d0943308a618ec37ec0950f351ac61d08e7f1d02164c8fb461787460e841d2855d098e3b9c22986c30c76025486846098a0228a22fbc3a107e60f848a845f389263aca163c0411db10ac616390ec836b0ac411981b48be3017401887c08bcf10bc6e945cf841612e22d5d38b0991120e2e98d32888f156498142e59cba1c4476e42abac82590c765429f869e480468f42638b46098a02dc05b01ca12e214cc4310416191a0edc7230e42185c16786f48373004400682cd0259069e37f8efa80fb39f402f84331abd018e6e68d0507aa3402029d2a51a120f8c742402f9d1e39b41e88eac805b00b40178e8b07a23aa2017c3e507a63a12016ce611cca0f647344007800e014c016802f039e390c0a2813f1d1612fc6d6405380a600b400381cf1c861c3474d4053805a001c0e98e8e805f00b40318d04805b001c0e781d300c600b46888cfd1c8a00b4031802f1a02014c00381d31a2217f40e78cfd0e461c7c3868d1d0be20a7c9a98cec805f001c39285410e4614dc1d085f3256e119c00381cf064a0ccc0174053800e074c031802d1a22073c192833307aa4a941ef8d011a1200bc686402d800e073c0e98063064a0ccc029802d07c20f74b1b8ec11d5a00be25d84bd054a0a62016c00703a6014c0e78e4900ba00b40d3881d0f1a01f40178db5097a179a0d3c02d2c7e17dc9b3402d800e074c029805d1cda00cc016807d800e074c0e78e490c12039406f8145027e3ab46a78ec10d6236d2016c05d0f0a4a64016937d1db500b602e802d09a64c62029c00700a658fc30b963b000e014cb1f8617039e58e2029c3e30bfa017400381cf00a606e471f8e5503b6069c0d09315006621ac436922905ca354403e842901be036469c92db1ae106e6029800703720b041558ec9027237843838ef707f713b401642ab800e076c14f82c1027e04e46d88d970b561c1c6e041db8e461c7c2f841b980a639e40a2813f1b5239a2043c7230e42185c16d86fc80a7001c0e780530e1a38fa029c3e30bfa01748e9402d8e461c8430b86f2800f018c016800719f2014c70d83ef2c8a4c544359229000e00b40318cf900a6395c70d4053800e387c0298063000e33e40ed802d03ba017404381b9082e388c07285ca8373001c0ed802d00c633e40438e27037200bc6d084c50e1638da0dcc00703b600b40318cf9010e389c0dc80df01b234d46b78449262239320dcc00703b600b40318cf9010e389cb1f81dd0e461c7c3c48e2f088e1c2c2018e371d8a17c2043c5f3010e388c1fd88670ede34d4acb8e2e810f06e471b85cf07c6017469980e510da0b9403e802f097a3682003c08710d2201c03181db000e00b40dc8d1d0dfe348424182ad05a20aac67844838e461c849068d0524ce3462043c06303b6001c01685ff0e3e1c840438d01037234742e7870b0c3a343469292a51a12167caea8298810f018c003802d0bfe4c541ea8d04800f00b4003808707c6016c98f4087805a076c04387230e3e34ac74d870b1d15021e003880710d200b42ff81db03ba06e424180532c7e021c3c7829907f621dc18290b91c8e184c74d86ff1d3d1e3e74283f50c39120e0ed81b9000e1f2c914802d2c6a39447304007805a001c1e783f507ee0fbc1f18e8b0906069c7308e852172016c297887721364d0c4238e97267a35e2241ce851cc20a666b98053066e0c9470b40878b9e3a6a003c1db0e461c7c695802d010e001c14c808710d23fa47304299805a021c003886b245258d49aa4007ac6a001a0dcc7230e3e34aa043c05b005a17fc0ed88470906218475a80e5010e0a6c14c8eef1b76173c017861d0f92589a043c05b108e4d0c6c485ff03720ab4390878f1de63a5c6ad8df91aae0a547708dcf10d24a6495d811d1bbe01c40434d5b8f0a4a649c092ba8f1f016c42387230e3e) (q (ReplayFast.packedGroup 6 0x47c49046b192ba29bca02826113e917de00e8015258e002a2cbc1530ab61f22160c3a10582122c2074469800e38147698ee121be354a160c2990d6228040bc890b058215e42aa85a70ece165a160c2c105321ac45008179121625142cd84690bee1f2438f8a39146635b41a785530f6a1ea440344698b4a0a643588a0102f20c8c1958c55072d0b0614c86b1140205e44858015003a020c46983a307420e9401180c10af211a42cd8487144602dc04e8d131a5617dc6728d3f1a760b046a64d2b8742339c6a08d3d0582353a358c299003a005469584730b4a34cc2fb86b11d463b3c76e808305823492699c5a5002a008c0a9890b11a6121c51180b7013a3582695c299074615e41d784690cd6030427c81530ab61f244a28a3906d64eaa403c15f01f6201a2cbc597146534862ac855b19fb28cc08f890a99f3258c06289b499e315dc2794c55804e0054182810f100d25fe1b89564918f0df49514871823e298a403c3a1074a3fba3edc5590aee169a383c2090fb5191e1049632853300541e7801d01060a622d4c2071fb50a6614c83a10c8e16a438347c3ab0e227a2d4c6a30b511c1eaf683e107ee0fb48aa464785321c1c35186470f851c1e1d085a88c8f0e8438383d307be3d7a14cc2990c8d1f0e1d094ac8f2b047c487476f874a4bea383cf5907d63da22fbc3a3074a17da323c3a10c8e3d747b383d11ee9191e1d0864707ba0fa48a94647874245741eb91788c2f15bc1b894828c0b4ebc9a345958aae50ca1d7c5791d31047e2cb805b005b16541d183a5005a34e42d185910b320f447508ea30a8900b62ca83a1005a181408f84730b4a1dbc1e98ea0805b16541d0802d08e616941d783d31d4518161d183a1074a33e4b1285f78b36164c2a2459587460e841d286b108e6173cb12859d0b2a00b408f85448b9f0e842d185910b323a0473f91f680b7016c2cb84fd0a12348214cc5f70742359a02dc59702b2016c2e783e919e20f441f38617118e3dcc7b486970d3a3db47b585d705323cfc01f8209252e1f0c32342998bae18bc1f483e707a23da401381d303ba3d14a0986050e0e3c5c14c8871100e48b40da8f3518aa3dc214cc01500460a643238f0903fe02d2383c0610f29185e02d85970b9e0f441f483cf003a00540418f668b9f016c30b85cf0e0e025443987b1114234aa1f7c3ef28d91c1e30b85970b8216ec2d985c30e0e25fc3d888a11a3e4f6431d84331ff23f241eb83d504423c2c0ef8fd292ff185c383834f1a65173e1d0858d10a61ea48f18d5128d621cc86b8d1f006a02542ed863b039a0ec44098779033a0014a7689c3034225fc70388d880b7185c2cb83cf0742016c8a891691abe3d6c02e83e322be1a5c34e916322c233f42c688530f5221cc04a80df0b9e082c88a8e73117d33f639385b30b860e844718d1702121b1c369916480b7165c1e783a119fa016c8aa83f51abe3d626b8c55d08a5016e1d08cfd22b6185c2cb8553118e1a5c7ac869d22b2039402d809510e61ea44298d7311c5016e1d091571f860734218820b00b625fc739911299fb165c1e783a107ba33f46af8f6299fb165c1ed83dd079e0e8467e8d5f1ebd33f62cb861707ba154c34b869d118e35c404a88730f521ec442988a119fa35ce2c485691d3135c61d08f61039a3c1c071843111b1359e6b38f5907b23d6a6b3c3e507a63d922fbc3ed0bed185e30b8d349ab70d640d0934d23f933b6676946a950709b41ac93c6918f0f3c6af470bac0a195a30bc4730742231c30b88530f52478ca35887321ae347c07d80950d861c2a30bc58d09fa185a463c01502b2008c05b859708e6154c6ad8d6715062364703897f0a12163442991e31a3e202431d930d118d2a0e2cb8d511505359e23985970f522a0a6adc4730b2e356c541c8531505356e2cb83cf0f52357c6ad92df118d357e00e80150105356e8f18d1f0f5221cc2cb83a1011a456c7b183e322e21a648bb820b01be22fc85a919503a6445a463c8c728ea270a69cc5a10b4616442cc8ebb1d7a47da3b7cea70b4a3b321d7c3af1d9d1c46315840e8b2f1c442cb85170edd165e2cb8d35a9de345a3c7c75f2125185e1d083a5246e21843c745c784d2550a2cbc5c70e22165c69a8d390b1a13f424286169a73165c69a87110742214c3d491e310e6347c04a863b1cdd165e2cb8d3910a635463d491e310e610cc68f4d398b8e528a69ac5c72946154c42987a923c6435c68f86c30c7620244e188d928d621cc04a80fb1c0e48144bf483f813a20fa3c7c55d29a9165e2e383a11a6a45a435885970e22154c1d1878f21ae227c3fd858d0b1613f42b4840f0d2e119a3c7cd350b8e1ac42cb85531a723a64acd85690f1e57ba69cc5c7074234d48b487111a7213f434b840e9a73171c1d08d3522d21c442e1915d0a264c3c34b91670dfe457a69ac48d0e211ac669a85a50b361ac269ac3a122d239947318cf88b2f165c690c5530e4e16cc2e183a111c6345c08488090da6227c266877f01f651aa2cbc5c70e4e16cc2e1859711c6345c08486c70da605640138015074203fc087904a8b2f0e842cb8a3f8b4645a22e3c7111a4228fc2e384730e0d171e2e38a3f069e145c695889f0efe34ce39988e29a57154c67ec8091a2d28fe2e384fd0aa628fc67e88531a5528fe2e38553147e214c6994a3f8b8e) (ReplayFast.packedGroup 6 0x12244b3854d078e162c18488530f52058404a8d7092cf12244ce87c90ada24b433583a3074224742a583c70b160c2442991e30e5e18ec773492d87460e842398ee70d22197c31d84730b26267433583a1125a29bc477854b08f628e4207868509fa33e4aca492d925a22ac3dd896712ba23a47578685135d259e49688ab0f76229c8f1854b0e5e0d3449388bf1d5e1a144b3492d8ada19ac9fa874706ee1a144964d7987460e84b1047079fd21efc3834d4d800e087a69fc3a122d2460c1ea91a8895b0e8c1d083a5095a12ac69f406380c658da69ac34b041605823e4c7c914dd345e2b6856f12c5252e0038337064a087a47ac3570eb60e5a45cc4150ada0f1c2c5830906f2214c45c88f51c96252a62ac13f207129a6b0191e128bd21fe43f858c948b0e84522941507aa298e1f18f5a948b0e848a883ef22f529061d183a10d321a44ae44a2d8b0e20ac42b4a138a020464acf49efac0629624eed2810715273e474942b131526feac792ac93530d8432e9528932721e46d348ff938625b432b88fe91f723ec96f8992933b00741d180230b021a0423880d1130f563c097497fa35a214a4abc7c31011245e32d93a691c7152c2a48a4a90e3161c91392de8f67054c2b291f6829303fc0a444158a9a1524487428da4a20e5a0b1c7651aee4e9c32e83630ace35e40b68265004e16ec0b194db072e0dec146862b29510a3614684bf05310a36469897b04b226720b1c7651aee0d8c2b38d7902da3484a8684bf05320a7407d85690742058c31585f682c727744df89450a1a495a013c02702c61d940c141639a2e009c6a680150742008c0b18d210ace0d8c9d38d770ad24a7c32e80b902da12fc14c82fb145a0a34509862b2a1a255c20a89ef00f225fa146c02702c64e9c32e828c8f5f043c267473786c2197439b473186c24ea22c9c5630b25058e48b81631426009c2e085bb0b6600542e1802311c6096c12e89a91ff207cc43c83610cba02dc1114027804e345a18dc12709f5009e013831a8a3f580c08c947e88af0e8c1d0865f18a9009e0138a1314c635341d183a100b6245c28f85470a9e291432f84568a3f0be436383431012479c45083111ccd0c6e0138a13051b261c12e88e2804f16cc00a8d1712ae09ec1468987035e009c0b1891706aa4c94534898711c609644d494052975009e4ab815114c60d2413d871b1a9a16cc013801d0b860ba418186d313de049c363826906e2045c145907129fe1f7a146c73114c6058c48b8d17069209ec4ab88e302a635342d985c30ac20c6c00391f70ad2147c0b286d30d8e0beca6a828d09fa1f9c92b87a313de053418180df1f7d147e0b189170ac209ec28f473194c6065418dc163122e345c13d895711c60e841d285610e62059418d473182c6245c1aa8153004e007400a8023043a088419b81f30c76197c8fb89a9148215a41ba80c50a9e1b1c0ba87b32a91147e1d083a506370c6c26741639afe05640138015021e1ebc6bf89cf060627bc1348162863716cc2e1952b0da509e63b2865d27ed058e3d782e91afe273c1a38d4d02c621c414541638fc6226c3f3877f1afe273c6a6887102c609e4a358da314c6151c9fb42798f5e0ba46bf89cf1a9a1d94a6b8a6282c7058c6bf89cf068e18ec32e8a630aa61cc20b1c7af05d209e44d48d7f139e0d1c0ac814f1a9a16cc0138015130e06bc0f88303021e27bc134836f063621c414587df0fce11643bf851f040e058a438c3a1074a1b0c3638d3f14c50c6e6cd831b050d1ebe69a8a632a56261c13c89a903e234d453183571afe273c1a3814f0eca1b349928397148a29a41b2837b0cae1c743d789ee84f309e45348d8f04f204bc534427990e2365c39f871d06fa35fc4e7834702b2053c6a685bb004e170c38f83572a1a0e5c4f782790dea0ba46d0826906e61b746df833929ba55e26d4c65d1bb936860138015021d365e08f876514c5363e3ad88709aff09ec68b4d4d81f635342b08d7e9b0747aca2f4d7f830603ec1d283a1099e238c08485b30b861b4c07d83551af205b269dc36d1a7535e600a80230d9a1d94a3d80b89a9b245c07f8d4d139d35ce1b1816c9acf0bfc8344d51868641926a6cd4d10e133f61a88cfc9a9b0e841d286cf1a7f157c2674d3b867a5454a8d4d3384d20bbc37093be9a57157c2644d218e3e054c2b391f69a2747fc0af4cfd84da0bfc15249c9868638b2405c90b144602844bd4323818205c2096c12d23ee0c8c39c94d502a6349c31bc02d0a2e33f2166c36d19ed04b6a6a83a11d02001c70a803f0bb60c9419983a5099e04b413d82a3021a0b341e78818859b1c7c67e8ea307423a041ea888703c23b72096c12d059a144c68989be859b1c844eb85bb0b861bcc1e589c8825b001c70a83a11d02176c75187210b76009c00e85c30502397469083cf0a263ec4379880b1dfa4a6431b8de7025a0b348798e3a9a431c7c68986c71465344e75183a1003a0054041888699cb0e8c1d28ef91df6151262ac56508af02cc22b49f588f2162a4cdd26f0b09201e34283c706ee266a2fbc48d081d0b062aa82c1092e27d22c9c3a307425032160c80705820a6400a83a3074a008c62a85930d3e12542fb88d31446151438f8325066e001c519821f12f602e4322809f1aa5315640389f5858215e41d786970b4d201e14c8d208f93))) (q (ReplayFast.packedGroup 6 0xe8402d81bb0c7611ac06083a308ce160400a944f003a009c366840709fa02f44ae854b069a1f5c43f40bd89fa02f452c8a5d074b152caf140bd823213f4a0d851d0a9649ec36d8a6e80471cbc68f834d11f1005605e805b001200541d08023016a19d205ec05b025a1ecc2b483a30742572431d80bd053213f4366801d004e0ebc23d8d5f07490ebe45f83af11d10e961d08a450d3a359a05ec01d004e267402d86cd025a0e8c1d0897b147228cc2b6854b069a047c48595c90f6618ec397889f0ff6152c1d2858909fa18243b784ef28c1016e00e80270b2a23bc1d0805b017a45848be85930b2a12b40ec8408895b016c05e83a122c212b400285df001246ac8be911d00d2165c42387cb249649ac2cc8fd48b2f0e8402d80bd22c245f42ca8408895b016c05e917d074245842c9859503be10267bc83d7081102f600e85c10b6619a42c9869d0b2a058c05e829900b6000c09685190afa12b205ec015004602f44058fd68813288c4bd8015004602e489d88d280b718ec2ca801d004e00244ce86ab0eca238c2cb829909fa016c4c5898f0ada161442888531146478c7c5880912e225b41bd830304da1e64493405b803a009c31d80090d561d942ca8597053213f4471899d08122944525856d0b0a214442988a323c63e2c9a3880913c61b0c4e1830304da016c818890e881318ec00486ab0eca0074013899d0c8a102435887848b334c2c23544e9840e13a22cac62b0b2700242e085b30d5a1aa43b2866888d30e84388412d801204b48e844078c5617ca096c48d091204b414c871f146625ec20385c10b6619a42ca8a230c8a11a2204c8d911d2191445f4407891a04b414c800712f61a8c34f8e1504123baa096c407091204b2203c12d0b26101c2cc85cf0812357a2e7c00703d9166609680090b821c7c2d986690b26101c1ca86a68b2f288c4bd86451465101e19b83250a6e0cb4390801d00121a8c20383970a3254340eb96492be911a61d08e711d26002476983d508d1165600a80230171164e29b800920090ebe2a5834d05831dec397427d800e09f2096c00923a1018e19b8d4c805b0f6c1fa8f58803b00242cc83ae80131a54013800902f2007434a80270012165c0168a1f0ab6054c03191f7000e0cdc19285930cd604b4349821f0b2a24fc4bb8a0927ea482c9ec412d803a00b434a80270012156c0a9806323ee0b041d08e811d463af41e888fa803b00b434a80270012156c0a9806323ee125c00e8a00805b04b434a80270012165c160802d0a2e28e2096c36d0b26018c34a80270012156c160866b0b4200b469c85a30b9e04b43618637112a228c43b93f50a2a251231bc34305821cac31d842d0b2a145c51140638d2a009c2c882c0803b007400a83a10d32020c03145938d2a009c00485970582164c31b8a1914de28cc1b6851514b24edc45587bb13de257231bc695004e002416085911a41164e34a802d004d04b60968ce48013002434a8027092a164c31b82c0801322e449680090f2a292a2ccc5a10581002645988b90d2a009c16085c10b6600541d080230b32164405b88c30cd200248fb880701425132403c3a1100e354c2168d3c916722e434a802705820054011892d0b32164405b88b3118624742e085b3074219a447c80090c8a027c6a991f6925b1a54247802691f7145c50048c3803a002c8fb8325066e001c10e48b98d2a009c16085910b32007400a80230e3e4eec8fb80bd001521de9fa87470ae22542403c2c10b420b046a18d450b3216448fb46958d2a24b4403854911862822403c695100d1e164d7825913151a5634a87850ada24b42c1866b0d0a22e40b188e310ed22e634a8785125a19ac45c48078d2a201c3c248c38d2a1e14335856d06da1d1c45587fb294521de9cf93f52c1e1d1a34ac66b0f0a21dc49688d90d0a230c1bb85490d2a4cdc47783a109fa1c4243bc479125a1e1434289a10cd615b41bb874711561eec757887691df57dc23c847b14451e164ce892d14a2152434a83a111f6287c6b887850eca1a5c3498a6f081e13f44778479023e248434289b504b2263c677895713ad33be1aa8cef03420c146cf89a9897e0a823c2c99d125a294467c899d11f6287c4968a510a921a542c1801507420e940118d7f1fae02dc0b1896314de15bc4d4858b13ae214c9b681690692478c3c2872c9aff26744778695003a008c06a9463205135c634a899d147224b452884751abe0e8452286971acf45a48c183d71efd33e623c88ee91f71a144ce8cf88d2b267447d8695143e1a1467cc9b504b623ba34ac8fb125a1a6c34a8cf908e6201e3358f47100d23ee47d892d0d361a5467c8473133a19ac4998d67078e0de41b989389acf258c4d4c56f126627ecad3858a92670d446b348fb925a1a6c34a8cf908e6267447d89d7135229bc404923512c523ee239892d0d361a5467c856d0b16214c8f1866b078e0de447d93a712ba202449948fb8cd624b4239869b0d2a33e41e3856d0b16214c3d483770d0a23ea4d4ca510b66005401193a7135202f449081af131e02847f38d3f84123eca67cc8e3274e1052520c56d0e81264e2468a3892cf15b4438492d925a10a41d183a112ce290424495c90d2645a48c191a91a7e17f42e89315216221a40008dbc92cf259c2c9869b1325259e496899d0cd60e8c1d087c90ada) (q (ReplayFast.packedGroup 6 0x1c15b8005085a0ea430e42b78bae00fc10490e28333001c7588e051da6177c1f381990bf617fc02f81db1c5d066698a80e181c221aa078c20b1a61021e033869700ce1a8c8e8406780ce021c75180f11dba0adc1fe80071c2a0cdc192872103c234941ee8ebd26f2358c10e80df040e2aba033c0f11dba3a8c04385370a7a0f2c17281db00ce0b6c71d82d10c1613cc7518069056e03c476e8087000e38540f08d25110e00c41ee85e5097a3af44338dc51ac6081c0cc96230f7d06660038e150e461c7c12481991df609ec36942e59dfa0adc0788edd1d46021c0eb8e3b0dba493c3e5924b05ca3b3c1f086371a490b9615b80f11dba3a8c04382e507fb078444342e5800e0b9470a43cb856e03c476e8ea3010e001c70a84d303ae38ec16d8efd09aa1b8c767924f03c21f2c443924b05cb12ec25e8efb0492371216dc7230e42183c37942b781e23b7404382db00123a8c0788edd056e1c94391872105ca3bd430683fd0b9228d426987230e421bcc1e543fd800e38542f285e11d021c1c77542e590fa3a8a16dc1d71c750ade0788edd1d46021c0038e1503ae078471d8d2500d24aec018881d25a21e3442396271dea039434c8ebc81e303c476782db010e076c71d8ea3056e3bd40788ecf07be001c70a85d3111d0ade75180f11d9e1c8c29b87210a7a0adc71d889901e20b6c76742b7856e0b6e3828efc856f0f7c2e140f19d46001c70a85d30c36021c391872101e2076c71d82b71a4a0b6c1ea83db1d023af433786a7241a0ab492787cb24960b9216dc08701e2076c71d80071c2a174c75190c50c26223c77a42b7810e03c40ed8e3b1d4617f40038e150ba60f8c86286131dea375c75e82b7260a25aa15bc0071c2a206c436910281e33a8c0788d2507c6001c70a85fd2146440a0d3cbfd0dba2f82078cefd010e0adc0ea8ea31c7601b40038e1505b6069c74093491ac6494c07842db9d460f5416d8e80856f3bf475180071c2a0cdc1928537065a0ccc29e8de709f6136c1fe8e3b05ce216c15b83d507b63a0475e866f043e3bac1048be487fb075404342e58c12001c70a803b0e461c7c0cf824904f644f477d41a78976069a16dc0472529021e0438e5d05b6019c77e87030e123bec34a8ece85b739740038723064a1c7c39083331dba0b94386906f1d9e3bec2d786f4810f3a8c00483fd031e021c72e80071c2a1c9419b8723064a0ccc16d8edd0c2217242f185e50bc2576477d88871dd6087c140820917ad0b6e72e80871a4a126c1fe82db20dd0ff61568e5d000e38540438d2500620cb439083331c760b7c16e8ea3249e1f2c9259105028a3bec76783fd09da067c9cd85d31db9126e09c8de6810f021c24d867503b21c8c196872106660b7c16e860f2ca11a560038723064a1c7c19986948ceb126c0438007064a1c8c38f83330cea1a564d494de8ceb019c77e8e5d0e063bea24dce5d010e0ff424d45af8b5e26a497243fd800e3854140827f07fa3bea24dcedd010e3a8c0038e150ba6126c25d8e81007e0f5440c449b9dba39743868efa87fb12fc6e2408787fa38ec39185370e4214f4043889909e1021e767849b1cba021c33a449b9d9e397409e8de687fb3b3c72e849b1bce3a8c3bb83fd0f96492c31b46758e123bf224dcecf09361f3c40d87cb24963a8c8798637800e38541ec83df07a63af476e8e8126f219bc6b1819d1dd5126e751860b249e360424d82ad045222146c94609897a37122f9c5af0de5170e30990c48b830bdc53445bb893a144426345b382da1324265804d0bde11141df44b189624e522ccc37f2569165e00485ed1179016600480590015165600892fe8b271ad4a9e44338b2610cc7e8842d1f8910ce218843322b9164e8cf8fdb085e45b2013c7e90f020af4185838a803b0d0471640098012007401340098b0600240c144579ffa214a20ac57b0e990e8e1a08d1c874321442c6412d86f604b214cc2ff24c5008e1bf88f4802b0df490940098046105400e8027133a345c686885110a6228c8f18299001229bc4b1880913ae0054286934f13f500569ad80148013005400e8027004610544ce8d171a1a214445191df053207cc1be8009248a3e2ca9c89388533009c00485c10b7616cc1d185c32ada11ac238848d0afa146414c83a127424edc5144415802a007401388e308ae4852204c56d13e9016e4cd8ee8804754ac00ac01d004e016c0118357133a1b343b28415002a2484286942f2a1a240a00ac01d004e143400e8027002a11cc02d80230d9a1054204858710a61ea4438949b11fd1026013899d1a2d058e07d815e823f1d6c8774023803a009c4ce805b299a005423987c90ada047c47c891d0a96162c42991e300464f6431d8d79121d04b617f900a80b710240b18153025a15848fb801d004e238c2b4801508e6162c42991e3091a15f402d8519053113be1bc8cfa82c700740b1440982a604b42b091f7002a007427785810afa146414c8409147113be2428014895b152c9a34469872a07b2204c4850afa582a1d0c99d1325047e2a6811f284a273a011c7a923c6008c4e7891c817b0dfc3a7405b92f6288c9ec8a32802b016c05e8015003a009c1d183a10d9a26744c5898f0a9615b408f88f92b9218ec23484fd0b1250bc429897123c6202494d896d080f1b0c1d7c26d05fe40c205ec0092b36) (ReplayFast.packedGroup 6 0xa4419a833880c707cc03181078342476a031c37d005e07cc1a88049220236cc160402f86a20ccc00382a106fa0cdc017821d29a60e5c0838062805f0d441be83970ed20d44199800705420a8c39283370a821c8c297837d072e58040b2802f017609441258263056e17bc34d845080c7001c19b8063043a1a4c1604779802e003405b40558afa01523bbd1ed28d51dbe68d81728e9f15541d9922f0a2e14ec264473b8aa20274705464f83f6193a388c47b0b191c369b1846b022219ac93847078bae1d42382c6eb0dca061a37dc56f22e5165e0f9824b240e165c10e46e783e6029c06693f08d6315ec3b0837f0ea11a5631d942c8d170d0468983a28ceb477c8ea464b893a4bea31ec57f0e9918e619e94e88c6f19ac91c46318c76014a304c48b263917fea3f81728bfb1ea48f1946b23ea1cb22fcc75906ba1ce22f8c57b0ab21d442eb8752842f1b1c17c888c8427084c10b83388bcf49f497d45d98d9e5244a6445d78c2648ac318819e8ba315d42e445cb8f4e22542e744538aa6382c2e5829e876b0ed405784528b9f21cc68f85cb812a18ec5d545c986f2477c4518d6d0e8e03043358d468b8715dc81f41b58ade48f42c340658c0206d2004c00900c916be0048d2c8a7f002485d44ed801218e224dc0092b49120e004954087fb002434543fb801237fa1e5c0091be90ea6004947885cb002487542db80123b52168c0090dcd0b060048cea856f002429f42ab80124f3a14ec0091bb50a360048e02850b0024a1842838012192a140c009247509f600492c284c7002495b41db80124a1a0d3c0090e75067e0049272830f00242e44029801200a203ec3510519019e2a5856d19ee162418495d2800300040c340538a9615b4160402f80924cd2000c0530c36000400381ed00de00bc03e80670002067c27e8007066e150419285370a5e1c7c39083330a7a069c9a4821d0b46474423993930542488c0ed86a10f0e03c45fa8bfb17fa2fe458b854f12cd076e60b8bd704b22b0a0d3c06f2692001c19b832500ce1c8403e8693043e19ac017819f09fa14bc38f878701e22f2c5fa8bfb17fa153c1bb93370b462fe2017c06700a6067c2a085370a5e14f40d3806f03b600ba0d3c00100a6186c2e7407d8002014c30d800703da019c029819f04c600bc037934900120cdc1928007043a01bc0c787250a821c8c29787210a7a4e4c04181c1037a011c2e486f508a6133c2f480f1034e01f45fa426380de150429b852f0a7a076e2cf93492726488c0be402f80de186c3f8802e83ab03b4936419f830e014c00087230a6e1c8429e8899055506669058d5c830f014c00080070c36079207ed2e30991038600495bd28b5031e17894c0810f001c0438def1c1a0a0c6ce4087a5420a041428da480a7021c0008067000e0c941998e490b9e07940378053018e0a849a48db5000e380419b8541064a14dc297871f0e4214f46a7821d2446081c5ee8bdf1626050c09a85531d8237642d183fb17b63b6c2b6858910a6478c38190d6818f173c00381e500de4e4a029c5cf000e07940378e011c9209fc9c98db48003000402980668147020c021816c80a70e542d286fa805f372c01740018002150429b80a3018e1fc400040318a8214dc297853d04625142000c0c701c2021c033800701fa061c00080051c02381467a8df701ca01743c4802b0b95000600387210332014c5fe81e7033e21ac434924b2532213c0008031102a34120cfc19f1d0a17f4881419f8906440c36c81db1d3d06667568ed31a223a3c07285d907ba17c20c3c69323a103f6003818723e61a4c0cc800519ea37dc69880fd1c1106661038d4f1a8a339c4328d40830f001c0c3819901ca067c7028ed31b5e3a4a0cfc19901ca03c40268007041238046fb805d0b9506660038cf5041234520c3c27d1d6103c6003818701e238120c3c209040e354a070c007066e0c9410e91f300c5031e043800701c238047568e6d0bbe031c0ff81871a220fa407285f11d1d061e00381ff1c02177c01f81d51c564a5c3df8e8f07a23fa2063c08701c239b4756806705a2021c0708e6d000e38042ef803f018e019c39287230a5e1c7c29e8263030e19a42148d8510261de40cf827b0da6131a0c3c52f0a7a50f2070c0c700ce001c0c380051cca177c3498eb51b9603820c3c0c700ce061c0cc869307ce0a7415b804103aa020c719806b1972362214ec2db0bf20f9c297853d053a098c263429d800e1c8c38f85e90da60a749a98d9c85b717e41f390d2856f001c70485e71aad066603380c7030e0f9c15b81990d2634620ccc007033233d215bc067018e061c1f385d1000e0adc3498e0910de37ea15bc06701ca36bc1f385d10d26038474b41998ba203860708dfa830f001c6f981871a0203946d78e60830f001c6f985d30d2639d40ea8e1b1bae3982063c08700ce001c19b8541064a14bc38f8721043e11440cc8e651be639b473881870bb2082416d8bfb17fa2fd44bc863d086234f415b81e71a02076c0188e7d109e17ec36b80c6856f075415b42db9cda098c6c342b7a616386cb178d748333021c0cc852f0a8211440038337064a087c16d82b70bf617fc6e582e5085a2fd41048e1103b637aa172ceb903b6388a16dc067000e0cdc192821f010e38047568209085a2fd4168c3e504c63b0215bcdcb0bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c3f841638a5e017c00d802502fe126c180812702c6114e3b180be82c7219c29782e9163e29a4a2f87fd0ffe477c3d4816308a624044f387d7a8d61e1607d91e488a7219c1b5852f05d24a242b485bd130224446b48453147516f628893b082c727c448c8a552512479428d81628a3f141c28f449b90ce126c0128013021e017c0bf852f05d247942de87d714d224422dec7850b7a147c4c047d7a3ca0dac43680ff0fae13f4283886f099a0ecc6b48a3a90db29a44e247d78a3e21b43d487d690db47942aa865728d628ec52a87632a2d219e05a805f11991fc60c9818d1d7d126e19e833f12d102d602f886d016a04340bd42d98eb235da154c09b02b502d64368193031a02d41ae86cf05510a5e94f8763030502d624d80b504ba262205ac49b0fe202d412e896e816b126c1a18e2d10021df43ff91e30ffa477c14b852f10da1fc443382e9031e004c00d8193031a02d41ad82a90d864d2c38a87190a36152c370861b251204240f38083129a145c16c40b589360d9c29782e900be061412e8013004202d447b829f0e7618ec5d5897c8f670d6c930429790da0a5c2868108852f126c14b91e50f6521f600084d090df143c512429790da14bc14b84fd09361fc443382d90f6709742dec50713010b662de8191003600942e281930aee127416c449b90da1fc424d42d98b8613cc37a82d92599126e02f89d912e6004c0c8801b004205ec49d826114361c8424d83850f6521b63f8852f00be0c1a3f8c7af00be25cc3f883810f651fc602f89730e261ece12c89968f5f49341c087128f1b0e14389c18f032234ba297d5bd10da547a1c8c5671ae503c6a4e83a280bf03c41be837f0722017c182818d01e20c7402f819305420a8c361852f06ca1ebc30d878d021a18ac389895911e2250436e82f50a1e4f9a389c5750dba1c4c3a2478d80be0634078831d03261b3c151452f80be03c41bd831d0326063418282a305421b3c07d86c313e204343f8405f81e2017c1be89291246096445a405f80be03c41bf837d072326344d8825911d5017e02f80f106fa0e44078837b06ca14bc4b78259119114be29782592aa625a2297c71d02a2231445d86dd2af90e464b2837b06fa26544c8871d02a2045c1c887b529950e461bd837d132a0bb4134834506ca1f846e4876c839b08dc119901280bf017c07886c3063a1d94a82405f81e20df41bd837f0f1a14bc02f863b06fe0dec1a6887d110e1b1c4e985751f16229c8f1872f1a3e152c47e817910b5017e1bf837b06fa017c196832b039a1ecc437852f10fe216c44383910d8e274a443c6c7136d21fe3b484951b162eac0dd8579089b12a4226487d8d8e24ba1c8c54b0721114613089f087231424a17405f8aba155442d805f14d627444ac89f1135615b41a281510721017e2e285bd0dea017a0e6c6c310de124c1d98325039a14ec267816508a121be2e285bd0dea14bc02fc86f0c8a017c36389d30dba26da437c6c71381213e28b86088a5f29ac4e8895913e226ac1a281510aea0e460f887f8864b124c74640f187220004427852f01e214dc38f87210a7a0c9442d854b0d8e274c497850d0ada551c2c489c510a2144c6b54325864a03c42da85c507221c7c369818d1c1a3bec10483951dca1a74a8f484f872214bc38f872114d6297c00089592a8e4bf452a452f81e20e4400085b50b8a1c7c369852f0a7a145c42784ca864b03c42da85c507221c7c369878d1df61da407883910e3e2624390898d000225a44c2854b0ada18ac404951f112a0c0c4518f8b12dd03c63d78391064a1c7c0c9818d060a0e5c15182a10d3a1b0c07d810d10fe03c44c490f511ed1ebe182951e87230e440c8819306ae1eba1c8c86f0322006c0c98391110d21be43e886f06a226242da85c50da61e341a8896906aa23dc0c6839321ea453488680fb20c521be437887c910f0ce40a9887f001521be1c9835510de21fc0c6820b1a7d21fe0098021016921f60c881930f5f219c19c4451802600942ae83b308a214ec3d74877a17e081c7de48718aa6536468f486f80064824437818f031a0e440f1486f90da0e44a8f486d8026006ca2a4869a8aa547a433c013003600840a980b5001521960c8819306a64c84af3833890b7272c3638a5e8b5b0d4c0098191031a00842d69320909f004c0128179021d211e8ca94ea8b9f1ea48f185ce903b05640bd48198002433a40ac3732aae4dca409c84902ca4a32405c6c30515201e2bc82be8fe343d448047d78ffe517a3e4c4f109e61b5408892d28f7f054c38f836324111ece4de86c7145d1e5603d95548f1b25a436389888f0b25a407f88f68c7b054c31e46eb8dde1e2a31ec37b06aa48222cbc6eb0c790cc61c081f304a2054c1af833904e609d42cb80a7015a00a215bc1bd24c506b6af88eff1e32037c7cd406395fe1b7456b402f805e0d441988063278d00be017837d03e60d4490491ef056e1e140d647898f123cdc83c813f206d1e263c48f29027241123c4c13502663d3a3c2c37d06a20e5c15b81f3005e1e143499101058202b480145af816605f20d6d1db035a012c2d74787aa8e328a3c2c2b7012a0df40f983511d6e00bc9049101072e1d943b48de9053a042491c82c1015a02c492c90db15fa2a04361863b21a10ade0f991fc85230424574406383e600bc1a8837d00c6) (ReplayFast.packedGroup 6 0x169a45cc681254d22d608894ae89eb127428884f4915f15dca734871834a3772434c1bf019e093a16bc2d705a60ce214dc29b0529216e13993f8909f14d4299928d263621223dfc49f0f211e363c683e307ba16848d4478da3260fd43c5c5a1230518d61b186348eab1d742d3415f86821ff43ff91df0f52475409b815e8e27411c0998f508e0f160c87046618ae250e22dac33d0b690c962ae83248427001c10943b58aca0ed22ecc55f0bb1170619e85c087df0f9c1f7464f85da34da0bbc55502ed18f62aa884e8b8714442e145bb86a6536a14cc37b053107562aa85ba809301240ea46178ac619822f1c5e325c90b6e19482da8be30bbca7245c58e3e4b5a161c381058516d6175943a89db0f2c27645ad86e2554a228c2f51fc90ea617a900c870f0deca85433786e24e3a18dc38307510b6e19b82da85a30ecc9ca42358afe1c143a8422f8afe086e1ab837f023d064e24e81918a26518208fc75b0e0e047a0c7c71f2abd06363ab929e816b1e2c347864f05a1017e2c18057a912060a01dd2fd10f900c625084c8804b07ccaa5402193ba162200dc7590be1004e0b1805700260d4c990865d06a64c8431d8003006206440c6821d0b5a02cc01d801b135626444d888c1133e0d242a7872f113e1fec0bc84091349006e00d863d0b6a18ec0018031031e1714010817926da1d54369805f004a237c4a9885b018a363202fc22f046a35ba012c5b50b8a1b4c31d821b016a017c01289c0816b23144758349010f1434029405f831e064c4e980258606021a00dc63b000600c40c7801b004a05e4093875500be02d446489f713c227ac1bb8192816b063c1b7821b016a251c45a895f0326254a10dc18f14d623945238a5f0327152422840b58c76045c1b7821b0a9615bc0b987b523c6064c05a89c08437063c46f8a65018a49c41198ff0832715bc30b817308f21ed446291e3016b0d24397405f935623044cf899511862694494854f08f2185a01dc353264206440c6821d0b5a02cc31d8003006200ec05a8191031a0d4c10e80b3031e00849b6875511720e341ca805f1c7608c46c940b5932a26c413089288077064c0c6802105fe5732018c19103261c841bf83388027058c0c8818d00264c8411091db06c20d7c04a88bb09f22854482855329fa21ca009c05702c600c401d8365031a18ec0c780130036197432f80b51356267c1a1854f0e5e22843c0838b05d221a40f140b5831e004c00d818d04b6239446a83430a9e1cbc05a88a10f020e2c174808303c500ee31d865d0cbe00ec4cf825b11a900ee0018191032600ec19c835f09f1032e04e879a80771c8400088bf016a00ec4d540b584b6239401dc3430a9e18ac397951f11420ba473340318c76000c02b8163031e004c00d8021132e0c6c10d80b5142a032c50288cd0f7e020c1e7862b070e48249b680310cd608cc71d86a123a100c60c780311c761a4c7194031831a00c470a8edd1b8a174c01d8ea324a64a5a018c9970036008434980d100610e1e4cb88cd0026006c3df80830c56547c0128755070e0e0c4ec81271276060c08b80c50eba3fda1c3c9970a9e286c49d83871d5e0c043da91ad1371114623c83c7046608dc0e686a1202102d605a88cc863718ec0b18191031a08741b0835f06b2285448288711371032e04a80b30f36241202bc45102c606440c6831b02b21c4c02b8a1501961ec44508d1f0c76476ca7789b88197154c0c8818d10e6368c04a91fb1371015e114818f002606440c688e306a6231c4a58001043a4b241e78429089e063c0c6878d019637ac02b8e1a8f1b37dc02b8e608637058c0c7831b0a5f1a1400a431b88a2058c0c780130322006c0c688cd120a0d7c990821d016628143c68a1b0a5e1efc0f08083091a1f44349824f2a7203044ec893b2882224450686d50afa0c6a3dfc18f031a079c315869f0d3a27f403d84771efd11460b182fd08a11c4e0c688e888a31dc438987bf09f20d7c9908191031a0874059878d0c760e0445788f70686114453548af92b2251c49a89c90a9e441c3ff47bf816a22bc3df8381070a23244758261116923de0c7945f111e1ffc5268a6b23c623d62a7955c911f223ca2f48f19ada08dc9fa431b80360094a27853b063521962a88e0a80bf219402f48ef85d609a4ab148e986c236a2471c37d10c902d605a83610cba4c8246dc08d021123661a3873291a7145427b48c39252045c4ca40978136025a45fc36d06d226c245ec3410aa2057a45dc4f9137122e60c9818d06b20a823ebc7ff0d861ea43eb47858d861e1215bc301056d21861518861054122ce93c93b690db15ec43648998af64ffa447c7fd23be228c0b3488d85d6221e1a18e6b0e5921fe2a5886f86860be46c1880890db1d746854867a44a58523f8c62b27111ebe2b792888597523c1c542c98a1a50ba14bc5070dc21c520b3cd6d25e64fd20b1c0b50a5e059c18088c91176017c46681630d860a5c47289c90ffa1ffc8ef91e3268e146c94488b4852f059c367816282cf02d402f81630a5e16d42e287af02ce1b4c18387bf06c6159c1c182cb059205b44758183116a12fc259954711b615dc27a416782ce004c01080b90b6a171414b86d28f5f017c0bd416382c602d445a41778aee05da0b1c8670a5e017c0b187af060d126e2b7850d02ff152c2c4416382c6)) (q (ReplayFast.packedGroup 6 0x15e43f9895b0a1e251424e8d6b103e22cc47347f386da0d0c3f985750a1e0bf41c58803104a22dc459c477128d1fce1a1854f06da1c7420a839f073a1fcc28782fd07161ff43fa8ea508ee22da3f9c71d073e0e740a887f31156227c40289111ab922be2ba82fd1165105627e88af0a22105452d860912c120fe4c1860912491056288841509fa20fc489860911e520fe28884fd129a18241658943107e22da4a6c2cb144e237441fc477107d251e1cc839b00f60fe220ac4290a2215ec3ae82cb07320e6c34084150ea60c741c18e9d22b612f41df804d24c1251652b860912b5250606289ac85b31d7416c93a70e0b17a4324870523d124fe2ba87f4915f13f44578511119b1cac4a748af8aea1c7427e85110c120bf445988af14ad22ce0a8839f073a153ca008928915f18249dd898304ba22ba427c63b0d8618d2304c573120a49dcb0145c98a0e1caa165c48b0a2e0b2c2e4860912b51d562ac87630b4d1cae1b686fd873e0e6c2b886db257e4eda165c517059617244b0857b0ea91a2e1d988cd0d863864b0d863b0dfa4a32165c2cb109e0db41a182fd11650b2e2e4894f109e0db41a182cb0aa6153c17e838b0ffe478c24e884f0686172447989490e562122165c84f06da0d0c2e482cb05fa0e2c3ff91e30e5a1b0c8f2880911e6043449842cb85fa0db41a1868b0f0a0b2a49dc8e31072137a427c84f0b9222da49cc82b08751d562aa8754926b18ec70c492d8d0249fa427c48b0b9224d449c895b125a172428b8555109e1da42d3484f869e154c0a7871b073e0e742b487f50f4e213ca3a8948926b24d449cc5c9127924d63b3863c925b1724491c17911e5006e1b1801a907f0e641ce92910aa220fa304c5590c11248617e83a2915f22bc46e45c98b92156428b86098ec61822457c71d115d20d641a84368b9318f42e4875d14da1c7449088af14ad24862d285c90eba29b428b857506f21c3638680c102ea22443dd86d5115651cc24588d5a71a513a469c5732c06141c3db9221120917263ae85c90a3615d42b98a5b11a6247c3ebc34f0ed228741b582fd05961f5c49448d382f2287417e89290ffe478c9a588090d8627543a7c10d23c917263ae85c902f20e24491874f11a922be1cd8507106224623a7c517125a551c08895fb122517263ae85c902f61d3c1b58343126a05942d281510e36234c471854f0222046417e89290ffa228c28b855b05a222ba469c7ff125d1d3e4918907143a1c6c0a8874f23c6238c2a7810d140e26ec1a4872b2a8e283a395c3b303aa1b0c0b2872b0c764bd23a7c37911a517263ae89230e3605441cf839d0b9228741bc874f0fba234e45387b51aba05cc67d86d50222234c507474f920e156c28b854f140e1d3c85e88952ace283a2e4c75d1242145c49c85c902f524e61b5871b02a20e7c1ce87f50fba1ff43da8929127605ca2e4c54f0ab60dac3ae89210a2e24e43dd817319f6044449d89290ffa228c45790bd0b92296a49dc39b027a414249cc805125f0bf4494492192461c6c28b815101f6248449789270f6a478c471854f0e9e0d0c1b5893585fa1dba3a7c9070e9e281c24883b3109202cc266853b12ea1b0c835834d234124be4908923071205e446a892d8e360544a6592710f6a19ac471854f11822432490c517026e04d449083950a2e04dc09a8119022203ec4968a1d141e15dc8f2849d262e1b0c6b586d511121c52496c71b0a2e05441cf839d0686517c3fe88a30fea153c457839907360ecc8a948af949e28f445793cc8e9f1d3c50349298686517a491c71b0a2e05441cf839d0aa60d3c3fa87dd0f4e1ff444a87b528d6368c396928901f61b0c4918927023204d4a2f91e5141d249ea65817306d62872491c0fb1246532c4ea8cfd13f1248e09b8135072a24861cd9134923b1bbc97d491982a20e7c1ce85730a0e1f7441c89048a4f05441cf839d0a4e1ef43d8817501ae058246ac9070ec2247a418c8d51062585a488c34306d642a2487c1791225242e1c1801a920b0e7c1cd811909bd240e1a892b89203069431381ec91ff1b0c38c48fd83e60c7c139821f240e012c01448fb870206f4126888f065e0ba493a48f98ac20a0426748f7ab52335a478d1df114623c2475c65d0eae4e9a474c1a127ad10262a7840891cb368ca1a85c691c70e741cf87dc91bf121c90b48d58a3a146c36d84dc919b157487a90d701f6227c9ee939691931b24140829d10d11cf62ac873c918b157c11748c387020c0ca03470986f63554a0581bd065e1b54a93824c8ac70db41a1885d0a960e2c384870f224e33a226cc5490811004e1bf83570ac6004a26ac4d909aa41da148c29118c923062bc8487249106ce83b907d09aa41ea030c23100c206ca08fc5e90c66061a009c013023d086e009821a845f004c1174235802608d205ac01301691c1600987048baf004c2eb401b8026006a198c01306610026009800889db004c276486380263a42241c01309050ff600983fc87f7004c1fd43cb80260f2a18dc01306350b9600982e48b8b004c2e242ab80260aaa14ec01305390a36009828c850b004c142428380260a0a140c013050114e6009886283b7004c0ed41a78026069a0cfc013033d061e00981868053004c0144163a6ca1ce2009c16303fe004a195c32b0a721d4a45fc5111b1522ee2aa84970a2e) (q (ReplayFast.packedGroup 6 0x2664375934f13b5149e28984ca82e30bf40b8856f12c205c42b78569030a23ac3ab8683124a095c49544dd8026061405a8a5b14ae0d8c26e8a0f0a4e0bf40b8856f129d149e2a4818d147913760c2821b8ace086a05ac09709ba294c05a894e89bb137429380b512c1149e26e80b50a4e522449e452789ba0bf42a585270ffe200440291e30efa1fecaae858d0c7611cc30486812b1e1b54352861b0e2d1826ac791e88a4f0d0c1c58365137d13760a9809714ce1c8426e8097291228441a1895506d6238408489cd05f2480440444dd89a20b82210c39f073a05442b7882e830b004c4898097122a0e641cd81850a92152c486891b0e3e22c43f9851312120fe623d95830b1a208c42a4185812e24540c2856d0e3a0e7c1ce882f02a223ca0c2c185123d02d62b780b4830b522404b8184861f15241cc839d07f20e42170c0970a96153c52140b582a20e741cf871b0a961f74429817e8027004c08c80b511e505c61cf839d0b1205c4428830f061a1fd2168c54b10ce202205ac4dd002602d4165c097030505c61cf839d00420c4c18a882e816b047408c81110ad60e641ce8355116e24dc2b0817102da0b444a4854908f202d42c4809f10a60b2c4928829050207d421a863b04450b462b0835502e205b41cc839b05a2163442b82cb104a0a04ac184211c7a250a168c47308f60b444a14171871215ac04a80b5129202cc05480af124a0b84239817108f6256c4a1834d29121074835863112c10b861bd839f0736163442888370606560436a82e105c609cc0e1802885970e7c1cd8851106e560436a8303281d02d61cc839d0a9211e4165401389ba004c1cd839f0ad6137c91088550b12152c05a895b07360e7c2b584df244221542c4854902e11416361814f8db6053a0b8c9490d9a24f205ac4dd07360e7c2b584df244221542c685890a96152405a801310821e940b8895b05fa052c07288d706c606320b8c4dd0ad60e6c1cf84df244221542c4858d10821e9417e814b01ca33cc47640b58ad60e6c1cf84df2442215405a890710821e949c882fd0296039445840b587360e7c2b584df244221542c485490a962434366891a80270e6c1cf856b09be21043de883d104a054430481731c42532c18a86fd0a8e15242a580b5123e241c486891b0b02004a05ac17306ea532c0b880b5124e293c3668a6c816b03041cc839b016a1414ac1821b135a292451885812465086e2c0821a816b285c4ed8999140e0d8c30b80b48a0b0d5446b88cb11ce185c3ad831a89bb025c26e8a67012e255404b86092912284226ec0972a8e25521fcc095059728b421b42bf939a025c08488e0812f20d415f82cb012e0fe44ff8a0f143a1414467893d0ae60464482883d108220943de894702e211dc06088b9140d0fe604b883505960e7c1cd948914b628dc4b088ed0ae6046428284df107a210441287bd128e05c47298477018226cc52785792709053e17d8714812f20d415f82cb073e0e6c04b89ff141e15c449e8379023214144888cfa812f025c491837907f2025c0a78835059604640b987b7244224140bc891887f3025c41a890e829f20d42b88575129d025e0a782bf05960e7c1cd872b07f215c436d852713fe20fc50385030aa6137450b88390f520afc3b1929f277602fc467833b12ea025c4dd452787f21cac16588210a0e149c41886cd12b520c61cd814f106220ea410c6db073e28844a4850306f2046468145278ae2053c38e839f073a154c41d87dd0a06229cb0b894287f31cac41a8a3d129e20d415f8a0f0596289c38e857506f22374287807b07f21b3452b43f9829e0e641cf839b073a154c1a787dd0a4e20841fc472b829e15443958507107520fe41a82bf059627fc507850310771c741cf839b073a15c436d883a8e571c7441a82cb144e253c39588dc906b14443c682bf106a281c41f82bf0596143c4ff472b88ee15d4395483f857e0b2c4ff88af08ee233a395c5510e5520d6165878d0aae00044a6478d8ed21e1624781768e570e641cf839d029e027441a46fd873e0e6c49d45c98eb202fa20ad1e30f5251ac3c290d6857f0b2c15f84150a22289c4698942882b0afc1658415144221b451b836d05fa172451385771a161d8c518834307161ff424e8d6b12850afe395841d057e168c2d084fd0dfa0e240bd81530f1a233494289608e571bf420a8948857f15e43958555057d1cae37e84150e5625223f9c95309a11cae16580010b3a0e244a686fd129e140c39587f312c113d62bb84f48dfb0dac20a8579107e123c4a285550b4e1d743b18a4f14921bf451e849d1ad61ff4497483f8712155c1658001107e253620e880f219d20fe4a6838902f6143cace825d107d1e362bc8d0b083a121c2ab82cb07320e6c00085452c2223048ad84a30d0a0f2ca2185e50f1a3dca4a9c39b1d0d25462e885ca929b0e240bd841d0aae0b2c0a9850f0c12206446e494589fa105428886091479246648985051211244693b84de9167054c43e48af915e16941cd918e915f0e6c8bc47d7877e075220ac7d7082a1fce3ae857b0d02123cacd85a68faf123c3eb8555082a1d8c98e46fd8a061bf23ebc555082a10a41658579091e169c3f9896114da1c6c2a7834305fa2464a2f8a5b0ffe12743eb91e3123e2024af489d48fe70b2c38e87f3128622bc51847f3882a) (ReplayFast.packedGroup 6 0x2b1c1a680a10aea142457082f90746223c0de8ad48a132b1c0bc8af70a96149a210c57508422b841d18ad5086f09b418092748843199c57b854b086d090e57c8afb08422b1c1a480a10a122b84a9d82428a131c14284442181420d7c0a985750c4a2b841d182b315a90e8e1a182b59f16476471642b383e60e043fb93ed1d6e252c0e482aa8487031c56a40a18aea0de42108ae101422b1c12191df1146059c3a281bd0dba2b52121c7fd2a4902861218af914fe108457082b515520284577865b299102861bc8d690cae028415982e90f4e53e456a42b58c2e29fa121ca7f08422b841a0857506f20ad455481f30c2e2b1c45687470cd61a949078243063a0e8ca9687fc8d4b0de43da87ff1ada0e2c06082eb04a20e0456a42b594fe1084570834106f21c740a8872b23be228c0b381bd15aa473c15a8d1f04061162210c42114fe2b1c1a385c586fa5014352442194fe108457c835706fa17141cb876720062bda210c42129de2b1a395c5530f4e225469a8d1e884310843338af6884317141a894f715521c2c577837d0842214442995fd2a591c5e08288488a4f20248f185268e0b152c37ec37d03e61baea9694e08d4b4f0456a46318eca18c2343c767017d199e1a887690c631714a6d44378a1a0de4a17959f19ee10dc56a4625805e171617f85c48c2f0d640f9953b034247f456a8ddd012a18ec3cd8af90cce2bbc1598ae10c130c1401742b38aa20de443282b32be517161308ad48b0b16144758af88b0b1614563834305fa517c3ff810d1c26478c577854f0e5a1cbc2c7c6c30c7638722c2c34305f2517c3ff91e30d8e2024949854f0c762bbc0598baa8a4f2b1ca778a7f0ffe214ca92849b15c214260bc8af6888b1ed44538d5d299610de36a8435822204b2210c5530ada16242c584fd0a1211cc3458ae687f31d84499439fa71a433a04bc2fd0041004e0098159012e05f21cec5d709e1061627e8184846b1a1c11a439b86ae120a1ccc6250d5d0cae2af81db0e690c6605089390f590c4e24e9560861f0bfc01742e1868204842b9876e8597107471e42858e421d4c195831d0b8a1514319922a816b1c043964013816a025c00982e1016a025c1428a67093a004c27e891d012e02d44aa8013050a299c2bf89150ac2127427e89ed06e2045c17a82cb045e298418780fb021a273413486c706920a2c3ef87e90b8e1b54278430f816a025c48a8561050a299c1178a610026143c515831311c10a1605a8097050a2552170c50714a50a1604b80b50026141c529849d0a1e28ac18c891509fa0e641428a6111c204244e6830f05c221241d9849302ca45a40718fc6850b025c05a8319002602fc4e689151aee1b249d3850714a6127427e82850b5a27b437892fa8633025c0c18097016a0c643b28a60863302d404b8955016a025c009873f0e4e1dac2878a2b0a0e294c48a8399072a238408489cd05f60c4c0b2830f05c2124c1d98fb501c644aa189c097016a042424e89150ac21c9c00984fd061a03f497d430fa9c205441cf839d0e3a24fa15fc5b30a890616a0f8dec81b71d1c3a2866b0daa2352057c0a9015e00a2069c6c7110d02d62868013802602d406980db030a152c2b6871d073e0e74210882f062633dc36a854b0b12215c41282be861b158424e8526857f0e641cd88b72b06250c0c7c49d0bb1061638e894f0a9610820a6c6cd0305036e00980db14ae034c05a818511ba053451e839907361b3432d8a0f29920db44e39519067a200c2c7882508e6560c7128a26829b15b438e818f061e03ec086814d138d063e23c88dc81b702d4069856d0e3a061415f830d062a24c417d818f12920c6418780fb01b50c6623c88b6861b054ca4f830d11ae0e641cd92fd07f22882186c71d0a92108215fc185016a034c0a9895b057e00ec52442bf816a0544069856d0e3a0e7c1ce85490fea21442c3847911cd053617d80db8a920e641cf839d0b0a214442987f50fc220a41868319086a213c14540d3816a0614009809714a6034c17d82be81a70b2c04b895511c204244e680d30b5a27b2069c09701a623844aa857502a21c7406d88e30f6a3abca0289a681b7025c2b088e1093a054c06d9437099e28ac43e849d012e0b845218a6108ee1c7c4a3857d219e108c40f81db23be1bc4a65811109f5036e04b856106aa05b424e815301b6132c0a682e114c21c7c867842325f61bc40ed414da17a21f206dc56102a6025c28984bb09ba298417084451031034e04b895502a603ec30488e102a21c742ba88e30f6a35b41ce839f0fea1e740a68827012e0e640b880d301b610dc5214609812e03ec4aa8575021a273492b89ed0ac2054c1cc839b02e20b84530871f0afa433c2128281024a4ec425f84bd1aee0e54894417189a21074244872300020c9414185130766508a05ac1850026025c05a817114c2294c30b8a668bb3144c97d44dd8722159ca488634862b04342ec839082e3061426e81710a92004c05a83150c12293c30bc757274e1c146bb460989ba06140b88013016a063c18ac54902a629b43e08a4882e313740098185016a05c4536895b11ce10849a7831513e63644375894082e313740c2856702e208bc4b088ed07320e6c2b784210b12215c4129583146e144c744417189ba05c450e88cf073e0e7449e81510ade20bc18a8d91018a)))) (q (q (ReplayFast.packedGroup 6 0x1a2c2e894ef18ed1a2ea778b888857090c0c58769085622643458cd529de31ac4998c9104c22eca345c18b048610ac05094750f6222843b4848f0d0a4ed4355466d8b76075c00a442b88562ecc3b4948919aa0984a778c91126631aa215c769014251d43d391df29121c2c215848f0d1510ae215866d0ea70d4ca86468ba8ea1ec445087a7114602745bc8bbf24060ddc5c4879b0c7624cc3558631274919b63ab8c9d18920dc458c442b979e3abc60542438316090ca448b570856190634288c088572c242ba837901422c9c75787bb11561d1c33588c0848702840c58b51161252245ab854f0ed2123c2158b2706fa1a1435686ab0bc2098459e893304862254857952c88572c24a448b570aea0de42a787691d5e1ed43dd91e311561d1c33586ab0c761cbc1a48b331266098459e440181d605ea159c4910a2e1a2a075c18b02f203aa0b5cd6d02d6039a075c18b01d60acc24a8579270a107420083b505ca145c2508812880315e49c28685019e107424a855b02a600042a284a10e6a02bc1de924685670acc07543c581c63e72159cc2d2b3a2fbc12c80a084d70e0c12ac75d255903ae0c580eb1746226465b8caf0d0a09ac5f793d9112a477c45194cb26e635b46ae81111906030436a825484d72e8c44c8cb7195e153c0a9835f03e6100444a880904c231741598c8281d7062c657848f002602846168ba3018a153c0a88a0b0e361d4c65b85751d5e098444887b50f76320c36b86d923c622ac40493f518ba19ac336875b08ee329c3b587290c8210ac42188450fba206c1e2826b021a044c075846b110640d23b5c5790d86145c08693bd08cd1d6e0098c5d04da09645f7854f14160c040d08d9f000a1b0c3948641292d1d4e2bc8ba30d021d743a983830256320c08b909308ee1fc46534735a15a1284172472b858e02e496d93448e0b16942d0916e8d670ecc28c93bc8317062c0c1463f83e654b2300c2f11d2910068ef952d26e60e0464143c780260d341bc854b0b160f1c42888531146478c6ae93470e5e1acc30085d50c7e1002312c25d2b5910265e7825b17dd090e4048b3284070bfc121418b8406062ca448cde840705f41aa818b0c4a102410194890a9614349a7849b193a214c18191e3101231dc017826d1816190e81e934684072efc3af93250d0615a418282028c4b062c31287050e56152c05080c506ea190a395d48918911c16a448bbe8c4b062c204d48919c1062e0be80a10316102466e810918e62eec3128c4503e60df40128cd10a9e1baa312c10918e62eec75787b523c620242a7959d19a110260c5817d01421c140f9837d004a1cac204952d0c4910262b68bb30812214445187351f162e5a39ac30f04051cae012837d03e62ef4669952d10a21362382c18b02fa0284382872b0e6a1d5c8ef86248eaf3abc9b98c228e6b152c24d885110a6477c45191e31d5e532c6ae880902221b540968c188e5705f40c5856d01422de41bb959d1766136442888a30e8a1b54318835501420dec101893305fe09b446d812d24c635f40e882a08e0b02845de8c471d5e477c42884d92b3a334a333c1a123fa059403e418b83162eec333940504c23262333cc070142096462246438a1a36420c5c17d0316199ca0287050e1e0984009834d0a960de44f2850d1b224cdc67b80530c021b5c31f864326be21ec85b470f84c2326a382c26117c91a962a5897f0935199e2b68bbd16ce080c286854b060a1624a178853172e478c13690310d8612b232dc8091831062e0c580a08c631b745cb4203977a2e24286854b0745062e009871d0c2e05441bc86311346311c5e7849b0a1a152c1a6885110a6567c99b8cf700a6478c08986010dae18fc10186431012210c22c8261031518c612c88f118121896428849a8c2f2d9c12c8b788b8b2f9412c8c228b6b0aac47e45858ace09e2115c7b50f6e1db43f6822a8a4f02541c84509aaee4a22210c359034209b443040978a1a025a1d1c77b101102860508a94856b143499b40a18746028415a8af7084216140bc8ae0856b160c15a81828747142457b82b515c22aa41d180a08a1302842848987156d05fe3fe8851112a0e2c0bf870f2b5d142615a8ae104ae2aa2210c2b502f50e8e44c90cc85d71d8409742b5a9120282121c35104da356422240a195f6028455b857502a223c41218ac705d62aa41a2825703e22b8415a8af906ae1d94a8687f915a90ad61a2889510a24f6415a42eb85d62b840508ab715f623c43fe8243158e0de4a8c42eb85d654ac57c42eb84862b1c0508ab715f623c442887a70aea53b453f959d02f22bbc57b854f1a19090e0508ab715f623c42ba82431552095c57082eb29362be2175c89510a24f641a682b58e562bbc53f848902f22bdc2a584ad0b121cbc36184fd126a5682121d5f915f2028455b8afb11e222543fe8379048629fcace8aef0a9e0ad45708343071655749a582e923790ad657d80a1156e23c4428857502f2343457b424381422adc57d88f1112a1e9c4398d1f012a18ec98640a195f6090c15a8ac701422aa41a283a315c2108456a82eb111e06c436e85b4884306f417c888e87472b1c55483450b89028615a80a1158e159c9dd827915ee2b84a92953b0ffa37f456a42b5abf22aa405083630aea18c4570833f086e0ad456a424395f62be41218aa90842) (q (ReplayFast.packedGroup 6 0x12685380490a87144c315884289e71274800807509e2490c29485b9247e1b4c2654049a01e429c2c180010ebe1d94480887b077e21f423986a30d3615f446d81eb28ce11c4279854309fa05f42c6885110a6477c45191e300924cac36a888f115a15bc6ae8824915b2df49fd8b6e911f1becad89307178a4fec5c7404986a6012403a923f02d921f680781ad214e240443d83bf0eca12742c1887d02fa15840b284cf0afa236c972933890fb403c0d690a710f64b1c48083bf0b0606b4480800111b62294024c0490eca12741c78353099e54fca328339042211a243dc00d034611a4aed81e289e715f4238958b271a4004279462d88d618b440c83ca90db070c092807f00ed219e40c82dd04ea13b2432c17d10b70c9c0b2812310b5218634b81ea8c2b079c30a924281fb03f4265485788f211ec2868631285e321a427c88528c11fce90e87f3043d21263ad9028908f58c47ab962922911dae3b5907e908b01cc03581ea908707ac420c57d093a4ec480092fa907f0004539483d8342401c8fe483ba5b213da41ac779269120966148509183d109e2138f1f01be3e7214ac57d02a605a410882950a7a1a9c22d8544884f036406a8f1083ef07dc014842710491e260b2878890634b7403884f68d7f088c2f6821c8a7b14f435f8338905f1504a27482580520c9c04948238a961524620482189461afc9188186903f048c13e82d69033189caa2480584d203fca90480387ee0fac7ad47f986b238a23fac6270d511fce02592c887730ee420747dd808e4a0a2e8c47b074102ae2e880ab00511f061b595188f7f0bf456747bd826a45223d6c2230442013c13e47a580e248fa3cdd27d09f51db617e82f50ed91e46092812300511b9634091e90b2e1b9415584ed0c4e1a9a3c1c6c3110d1db617d8c508ccb50dc971830c8ca7199432981868ba3174401444e78de21ba4273475b81ba03547eb46198de218623abd05b212604d48a246ed8d42088a31fd41507de298c8a8463188f611e46614617a29241fc09d8f568597134416580008ba309f49bf44c583e613122e2c043072113a605681a3044113161af93988967562ca304327814e1bb2158c65d240d0a6e1c0863e84cb0584a958408836b160c011817c812310243b28160804702440b084090eca1b340bc83570142543401194db060a1db43ab847919aa2ecc63585ad1921051e15885cb053a0932048c1610812159c3b293f70c9235dc13c86cd02f2054c1ab871f01425434095802329b60c14048801f05361dcc04480b90eda01043ab87830a1a051c0da8c9d19220de42a48f8501b236420dac6f706e2045c84a81b50a920c9a0a3c6f70ba2470a048c40902c21d941ab802306fa54342b393f70caa35dc0a9871f0eb60e42011c16108120d5c3b2950d0256159c9fb86491aee09e436681530e3e028430b85c506e20bd408b8091003e41b486a87731fe6008c06286f70c6241f2048c56702a60d5c38f839101f6131413284bf01de13a41c6833903fa3a0c04884b30a8a15a40a380d901be3e52274d07b1f42419c83a850f09d11e0e3b28519073618ac3bac1c103cd1dce1c6830526c11db6a4484088ed704cc824475b81de0ce40fc88c88eaf337c6398bbb0b5a326238bcfd101aa408a387c29d0d551c2ea4981ba881305ec050816103061d8c9d3864906c64eec24784090d0a1ab431084828ddb02b4014466389421c5a328c6630ca2061a00ed49d00391a2e65b86dd190518961c093e088131894204468385e6211a336c2c7259111062b4844108571d7c34140138856004a32dc54b0b1648949ec463198921b744f445d18c622efa193ccd50dba3242159c2b3013e027458d42b397fe026c5a842438ade1e0c37d41618142062c12181610566190462342b3892a096c12c8cb518121da41a9865f2a1a2ef43578c9b06ea03143158117198e05bc17a86ec80fb068403e42938d0a123c33686ac82c3090c0c580a102c232d45de825d04b63024623889919c254ec38741618486334c0c580a1177a0acc670832706fa05e45aa809d0aa21da40b08c090696505c3d394ab280a326a0b0c37d03e64fb42dd952d03620ba43d381611b460c2c63a82931266326a193cbbd188e09643b48c0906a6543438742b3925a062a121c0a101d60acc0c5824311320c9c2e8834304ba2d9c34288fa8ba30d0c12e8be5018e2d9a193c25d18150ace0c580eb04860acc19384f88b971c8c93243278166054c2ab8579090e0c9c2ee829d0b1f1c8c3df43279de21b9c6a380cf05010ace075818b04860e240bd8899091e1a14159854f19aa0c9c5d942b38d0a0acc2c78327aa760d0c37381f302560bf4a2f88690ffa0a04a96810b0e6a0c9c07c80288b1f1b9c17e953910d204ac64e810b110e00a4363826f18ed0ace37382fd2a7221a40958b970216221c01486c704de2e22121c0eb01420acc12180eb071256740bd40138026211224cc01326bd10ae00987748803004c3b9424381d6090c05082b384b609745e74243871220741a18243164e30f45bc854f05fa517c3ff91e30cb655749a5810d0b1d090e12d80a081d703ac200842b0316090c15984950ed2522434580010aae02842bc8d8b0b96174424c863b1b2a06ec25487908d171da432f84950aae362c34581bb097a12ec70e45d196ce1744605468b8b96) (ReplayFast.packedGroup 6 0x4cdc0609446871b0a0426e4295953a2ad455e856d0cb50806286805b8ada016a0d7c25d17bd02b60d7804f00960e42055c0410b8902360f290f903d50126024808d201e160c1a9837d015a0e5a02cc1f300b1023680780490ebe0e9203bc00309ce0cd2024c583201e012403b80aa80931434024900f2a5601dca4682012c0e0d4c2c4885323c6109ca86829480ef0e3424e900f06a615f4046845d0a26064c24692fb00ee4bc434986970cfa19dc2fa9453081e061c45285390dd248fc265445da88606841829383010601bca3281e4871b0124807952b071a0806100959d2b810e36024900f0a1a54ac3af838d2c0e162442888531146478c0d2866b078a0de4acf8d91022203044518d5d0daa4caa213cabb27f62ac21e2ca8b27f62a621c6ca9b16021a94566432d95322c041308ad8852b581c2c4821110a64c1c8f186dd157e4fec56c421195364d3c56d41dda85e2a320e6c1a10ce24e0c0f2806f0a7e029c41e41a5a66e4fd41bb8a8881a31c94a5240ab86a602ac0be4055a172359410f4049a01e0d4c02480550b760df42c180ad82fa14bc039cd2903e6073c0df92551bba0c9ca9882aa80ab01548078049034a20fc039405580e6015441f40738b0605f4024900f06a601cc055c30529ea199a039c04901a237c480780490b0605f427980d127e60e240008585015a510c055807308ba556a039d56f03fe54cc8d8832700e6460c9559120815b160c0be900f0b0a0d4c024950d09e603449f9846b015a530c0e640ad8b0a0d4ca8693f3015a07362598211265502b6213816902ca02b42be84730b0a0d4ca8693f30222562c238832d0b1a214442991df1146478c0ee839712020d941df84cf0da616e4ab981eb0c360a542b694cb0e8e07344564295852a0bec17a8c5883bb0d4c21380012b165434174838d03ba075cab484eb0d4d0776239842702d2059400081dd0c364de414a432d89fa16ca14ac50d0b1a2154267877d11fd077614a81e6838f189c0c340d1838e012480780d1034b0d4ca8683c481a3071ca2181c7201e0d4c02484f308c6160c068839702fa0cb4aad40d1838e11840d2862b01a106960e3900f06a60124a8684f308c611842be81a503ba523434886270796252c11084a326221514442854710ae13b682d909302663dfa0d2c1c7201e0d4c024950d25d213cc230857d03ce069435783cb071a221410986bd26710f164428192851f252c1a9828f072d08d61bf8234838f071c801421586f6172a0e3c049201e071c34c8691042a07840ef9480842b14f4a9a41c7878a19f4024857d09e6071c0038219034a1abc276845b09463e5a0e3c3c5201e0d4c024950d0cfa13cca5481c70556085429b453d81ca037478f45378e4605a40b2838d06721ae4a4841c79296071c35743c5809213cc13a848d08b60004aad42758eb60f1442441c788b6556a02cc1c704ea016419c4331918e071c198452983e60d4c3f944f780e24902279c003101a139e31d8e588093563c8078049074b160c693817d0dce139c2be837d03e60d4c2468685289e48e400a882f0a76033c19c827524820e9435e84fa89cf1b9c1ca802f0afa0df40f9835300020ce43429239002a033c13a853d02160b94a9883a484eb09d40e485b4874b49049d984fa81fb127407e92fa861b1c7c2af90ce85af127469542cba02a03547db41f797724d3c64b41a38d26514a068c513082d02ae23d84790182160c0d188f70c622ea428683a48127405406c8f4e80930124049806b201e0d4c2c18d2702fa4ac496e80d1043a023c003955a8127012480790a706a6160c04980ab0a2618ac8e540ab8afa24046938001015607da049c49d0092024c289884e812701244428583201e429c46d857d03461d943af8d27093a0e3c1a9809309f6084627e86d5059507de99c86e90de213b20d1d59d02f902ae038928f28a60b5c34e81ea8127240446d9461104214f43108845251d01262c180490126068c289807f010202ac331817c834720fc0494181893a060403b808281270124807838f214e0d4c2c18093034601fc040862b1a4e05f4432856102da0a0408287ad03ea07dc34986590b9608740c381d10c31068e3b2849d071e0d4c0d1817d0ac2042c04181c328920b7440c82e3065e0efc273953f0c9a133c0b2822283472094052887502f9024e024900f214e160c3af8765012613f428981a302fa042c041806f103215f408583bf0ac2127427d86d50422133c08682cb859615b41868d5d2b9e1d12186c8a71156478c3dd87fb111e56442c642cb8c621634428885323be478c4478823115a4d3c6144211aa1e4b9431088e88347160c80790a70092024c289806d252a4d240d182210d264faa049c765071e0d4c69382cb00fe18ac27b85290a6a14dc0be8211107620640f281a1061a0594049430d82da0c34193953f27f1084603f945d247e49049e4816d286e0ce41db821109e6079227bc49d059601fca30848d25f605f4978945d0c5a4b8496742cb8eca1274165808300da01bc03b817d103213dc29483bf0992131c08692e48597042c0be4093850207d4049407780da4ec2024c583009216bc40682ca8093403c1c790a706a6160c02485431202000403b81ad101a1bb435086a3065e08840f581a3038a070c276881f2a3901de4128865038601da412c12510c9))) (q (ReplayFast.packedGroup 6 0x1ab42f08668828f400c42891df0ade4a24429882902a601242a4804b08ca17442b3876527ee18ec2a3814717d205d604f81750871051e3b2856727ee192432a835529b61c7c1be856f10a2477c0a98147065e1d941be839b095a19fc37882e7049e044419145478eca159c9fb86490a8d174642891df0ade4a2480180490bae17441c385f48baf012c42891df0ade4a2402485d10bea0e542eb45f59946196c5f445d786fa15bc42891df037a1a141269411065e0304a5e82dc8ba31934428455f872a53e2232d00310a2477c2b7928908ca1d942af838715b5157e3b2856727ee1924025854790a2477c45184f182ce12b63b281c107351196025885323c6012419694050b890c36186960708f2528a213c67f084d10d65af865b17350ebe0de936f08c90e96003805887430cfc608415f86820e840af945f0f4e04f433a43a1a3ae0d040af814328bd0e369ec880917bd0c362a48d0c845f15fc21541858f7220220bac41b0619012e807804b02ea2ad40c28547104608bc5bb8c430a1a4bf4326959107410b4e2b3822e830b012c0ba900f030a522462141858ada012c0ba850d0b1221443268b7682eb403c0258185071a0b4c024948902e90e36286900f00960614169804b009209645b292fd0c9a17445fa42d38a9a151cae08a7d06ae1d94117949b245635dc2868af5158a19243618a9304c20bec1cd8ad30de215f497e864d26722b943ce8851111204440a5858d07ea1c620c2d00f2912012c169850d201e012c801838d0ada52240c293072c12162436a88550f422edc2be849d29362e1c27884fb05f6144c08895bf17510e362b6804b0a1a1624428864d152506160c282d395ea1434b048bb8830b0614121850d0ada1624428885323be478c8b98295895a09ce361942f27f62e541d78b86848715b428685892bba214c8f184ad27f61b0c1d78ac4830b15b402484710a1a162442891df22e62d920bac259180902761748718810f1d943af8cda8097090c025847908e602742a4900f010e2aec9ec948923c62af40c28a88810f090c0ff804b08f211cc04e8549201e021ca4485c5112a227c8ef87fb02ea2a6a043c243009611e4239809d0a92021c1bb850d074a2a620bac56f06ea05d40b98589018204441c64243809611e42398549201e012454e9489155e0ddc024850d074a2a1a0f4c75f2195012e0f48049013a403c02594890a1a1f0c23a404b8a1a027402481e90e7e090c2b6900f0a92162c428885323c609cca1388a31dd221346138b2b16fa357436a804b062509ce4518ee917a62f249fd837b178e0bfc136879916b5090e14a8aba83d314340f4900f2912012404e85490b1a214c8f182730486149c98382c58daa192a139c58d10a6478c4288049013a152480796070b8a4c1c36a86dd065a09cc4268313153109ce5568a8727f6571c21a8a9e83d313f42a4809d0092403ca44858d10a6478c2af82430a4e4c1c36a90030096096402dc05b16bd012e807837b06aa054c2be8049093a158428980d1000216bc21281fd0a7a172c19c84fb04e6158424e900f06aa012409282d3058a00a4140816d299e012c02688f929be07a22afd00309fa163442991e3201e5224024809d0a92171498386dd0abe0cb619693d91541171658093d9155d157e0a984fd0b1a214c8f188510092158428980d1000216bc21281fd0a7a19341e24527978a4f645b64475989e4f645ea438d89fa4d8a11bcbc510122e3a119d34f1945067e2fa82370466404204ec50d033e17142a4809d08ea11e42da856d0b1221443268a90813b403c3b285c50e3e15242c68853105202748018585274e35dc31d86490736149c2d7838d08361bc421c82110486027c5b64527a01e1d9480193a70a9202746bb863b0b1a214c41493070daa0e3638f85af08364e3421c84bf0a4d02762c688531052214480787650b8a1c7c2a4809d02a6159c2c293a70c760e3455e8bd5219e027ca16438da01e1d949d3863b0b0a15242b381530e3e433c20d864d08722a2404f8b5a813b16344298829201e1d941ab85490092027405d8d610abe0c3434a922a834b076c1c6419fa01e0d5c3b281a509fa12342af849d24564bec32485d7033e109e30f86ac834b109c23c848d0afa17142a496070b122144451862d034a19343358a8908d6513c97893070a7601c4a57462d8a9217142138479153618c455e414985f60522213c48d201e1d9475d862d09fa157c24e819301a2109c1cd462d891a403c3b2862c8c9b228c8ef857d2832532c6ae853b116918c61ba84a32b3d18b628991a4813b18b404e809f162118b66dc8a748c3330a49a78b7e8beb447c11890268b8b231480745bbab62152c97e8cda8b730cfc1a18c0288af04d422b45b58c6257aa170c37105c1057e2a6815e89d714ec27545b38cb21fd22d7c1532ab508d611a93e48a870d1c40242938ed20a4a29fc359279103ae39380ea8a7b0dec48142d385a655a2158c3610561099602482648a6f07cc23242b787020ada297c3730f9114b61b5876e89d714b42d9429785ea0a5a273c0c1215a35aa259c36906da0dac5bf44a38222064a230c54b08c111c60248aa688c30d0c04b41858ade229c3da88531aba4fd4a658d6d0b121b54335811101820612043c34d0c8a021a22ec57d0f35109e97d867d0de2221423543a59b22) (q (ReplayFast.packedGroup 6 0x19e017804900ce02d466a961510a2477c0fbd603177102d6033802f0092016405a8cd280cf00bc0338cb319b600bc1398c71200601240178cd52c2a214c8f18501177207dc509826d05fe0c2481e872c84e7012401782d119a9019e801802f0092008c2809615052a214c8f18ba1176e1b6c1398066872f0b445db438d8a1a0e8a198c0ff05f647b2190c0ff23d90b36190839685930c049e2424184da0c04a53402f805e403a119c2fb158100bea44802e84231a14a9c41478966546202cc5010db60b32017d00f00b2051c024900300460844017949b0a0211e42a4856b0b0e214c8f1885123be149c164934f1b5609042fa4147a0060124011802f042208cc1aa85490eca35dc9d386490caa02b4a86812b028e11c2119c5490a0215ac23c858710a6478c1c6885123be149c1648233061f36ac120c1bd1fc5084601780492006152410880230a0215ac2a4858910a6478ca4d85c484232b3402480230a020d5410882d1160208de3b2950c805f012480180230482152411b830f0a9204ac182802f08e10c3e1aa82ff26e908de2c2830f046e328c1688c58846f15ac280858910a6478c9a78236861f14042b5858910a6478c42891df046e394c6d580c10a6e313c1688c1e84831524024900300461404108824116021c7c18742418a920b441208acc861f15ac280858910a2477c54d815f1b562af406083308583114465142418a022a6c108815f061e2af202cd0030092008c12084d910a221543be80590a920a5428087651aee1b0c01188a306aa0b04a6d82e92a450b06a868456848301242a480230a020a5402c856d04821622121d2db07210906011876510a2228c6a483552a1a2a3210ac4311e19029e37193ca80b315240248023052a15b4280858910a2228c6a483c508f2016421a88550f42214c8f180a704820bfc1369041037a0adc36a87410cd6093c96d8e7a814f152414a856d0a02162442888a308f2090c32d825916f9016602480230a9215b4280858910a2228c6a48295080e0df40f98059173604ac168884b170219ac73d810b04de0b0202cc1f306fa2144451835502a60854425866b002a0724155921d1296087c0538058880f15242b680230a02162442991e310a2228c14a84570db650fc5be88ad080e019a1e2c5490ada012401185010b12214c8f182952b26012401185010a920a541e244a3861e2a2a1e2c0230a9215b42c488511146352454685490ada162442991e310a2228c1e2943f061e2a2223ac309276d0b262a482c90a4d08ce1198bc488e3140430c815f173a047437b82f50dc21196850839520f9115e6a4943f16e10b260af8474852b0de45094243a87e2d6a0bfc5070db64c1a0afc375142502d61a1836d0ada21742b1817f0ffe228c8f180b519d1021e1b6836b1771016e19f833d17b1012e1b586008093160c024818280430d042a6856f06d6057c2c4802108ae567a024c049010e012c11784730b6a1a1423580c100b614346f88bb90eca16ec251941a80930124801804b04861d942564243852a400c043804b045e016c2c1824308ca152c164446580b6080497e88568487016c23895c104850a56801839b010e012c117805b0b060a542a595c1059316ec47b42958ada400c2868589052a1192100c2c91729021e8018087009608bc02d8201177214342b7858d078f21448ef9289070e325a100c0870096400c024805b04020f1c256cd77274e192432a8315015a051a1e3c54b2b620984a028c94840315b4043804b2006016c2c5885123be228c1e393a70c9212b42788200895b021c1c39002878f15b42c5885123be0124043805b009608a41e3846590a6478c025805b1266501425640878092012c117805b08ca301457a8087177214342a5856f03ee1634a13885316a6478c2a344658ada016c3b2804b294621448ef84650a9656c4944855f19291196801805b0eca15b4a51885123be01240258229052a0f1e1009289078d0a5642991e310a2016c0248765009611942af8294878f32544ef83c717c5151e9fd9347080e31c214acbb70a1a0a52121c24315e512b65db93fb170d08061008b9488cb214c8f1885118062d949fd94f905fe2f6221cc7930cd10cb619f833d153d0c8e1818708812f15b41b68096861b0c14a6d41758cfe52e20a3c37d03b612b433f862103ce093c126809d80d64c2c0fc82810721016e02d8583030615fc215804a80b70c342c18183028e21543be885323c6400c024804b06aa016c23984790a1a564c34287650d5a35dca6d861b0d86027202dd0030096051c42a87a110a6478c41488511146054c02485490646159c3b293f70c760cb421c805b02ea2db202dc7650ace4fdc31d8153009215240ba850d00b510e6801885310aa051c02588511146478c3d0832307371d941c3432d8a1a2a6c1c381dc864701242a485272b2614342b68323285e10d2191c56d06fa090417f826d0e1206f415b90410246049436a8029148207e4a8842418ada1524120884d171a0bec18181bd0e1204440a595bf00f252645d7424196d620245ae41478b06051c0c141fb87024ae20a3c85123be15bc94488550efa400c0258355028e11cc23c81fb0ace1d9439c94db0d860ba428686850e32186c35641fb80960df442991e310a2228c8ef8049065a1714a7c81672a5a09040fd83950d56) (ReplayFast.packedGroup 6 0xdf473d903101520adc6aa86cb0daa04443c881a900460304a0d851d24f504a62b2827b0076160c094875f085608bc29980230256140408c90970a320ecc0fe810d2b1104a60a986cd02520c360b8802281eb062c366830d153243ec0a9827b007614345b5837d06a22f142b680f504da0bfc99d8399177a1b6c73d810d2062025485294b50d9606f46aa8195053a0384126811123ba020c0f7855f0c760fec28e84e1107248843e988a908ea083a1fdc56d0b1213fc429830911010e66366827b00760c3454c80f505fe09b487d8e7b01521e446aa40f5978a03d45cd8ee9115604343fd8bf1045a2eba186c27b00760df418689bf17890c365b58b0d0a1a15b4a148a9881eb03d45de41cba0c2093c0e582da856b469484984d723050a661ee91848507152c3bd929a84a315242a3424b8c421dd20d4c17506b606a412582510cf2098c36883fa83fb124c213828307321c3a0d4c32f03520b6a0dac6230c52061a0bfc6d527cd04b61a8830c812f315479c403b812e403c01d802081eb2e6c0338bc4817b1c842c0846e807707dc280835109a6160c01d83750232057c28e854b0a9a340c36a80bd06f609b417f81b5296a4f1436786cb07fa03d4aa38b5881eb384c07a40bd8a0200ec1ba8cfb23be21442c684730232057c28e8d030daa152c0fb84d30b0604ac36680bd025302d43c340bd86a20dfc3af8de5212e02f43a885190cf614d4192928d050641b475b403b83ee160c230845705fe09b40fb86cd06a2134c2c1818b01ea00ecb0a82b510a635640bf8b0e81eb062c17f826d06f615741a881531cf60434818853101524294003853d216641b40fe83250b6e1464976812d0532074c03a86a90252112407a84c888af07dc2c1846103ee1b34a44849b0a96585442888a308ae2db412c8a9a89372dac12c8a9888c3384c0be42b582fe2f120ddc68108d506d607d83750ad6134c0af81190a3a17fc68182e90daa402caff9262812f025c0da418d8afa52c20c5c3510b15025e04b9002809305c402440978b0e012201dc54b0a9a2c32017c4890375008604b802116de00bc60c95470ac500be04b8b6f004200bc3668c1d093621448ef850d0a964d3c60981e9183e0de415a921f1ad9008604b8b6f182a0084591802f06d615bc2308c1d06c6063460f95471832025c5b780211646054c01d802e812f403c0fb858302fa025cace81530b6a126c42991e310a2062c1bd826d05fe1e64a44854b0c862f520c5c1530b6a14342a5934f0d9a160ca44818b185116d636685832912313c0c5d5470315025e2c1809702fa1b345be85b52b3a2d6a2dac54b0a1a0d44a448b7f0ada50bc2c48b7110a609b417f91e3021a18122c5c305264902d608c850d0169161e0a981708ac7522460f455f883a0c922a4c76b027e04e481d45479e7a3d5c09a8f2e8a7714ec2a341a98352570a2a3c55d0d66133a1ccc493073114fe36d868a8a3f1b8456d44ff89fe147a29bc6cd03ed062e0b8818a8a63150476f4529891252c41e5c67d083a163c1e5828307763b9a293d59d03ed147e36d8cf68a17010497343a186860e82118c0fb1de1040e081853e845b142c388422b82a2045c115816f046208b49f14317862e1e62144c6c70e2a2224445883723c651da102c269068a1ffc10287e10511081638d87fd0ffe11648f18204895b13c42564505863e4e1a278c4f110060cc2278c3e507e20fcc7af44d99eee51641ef8f64895b521c7ba447980a20efa087c00d021d03860c380e127a10ebe1bc91df114635b4a6580c10222504498983ae88e317c43a243c58a0e0f1221ad2890a12495c3da87010fc2150a203c5752a250f1e17e851e875f0e041d740ad86c6159c9ef80ac878b1b6c885943e8747099c776439f8ae60bcc09086e1277e0c2c2964397a9e63aba189c55509950b0e1a785fc85631444189427983e60d4c38f85850eca09e432e82b10e6e536c29885292a5e0b0c3b94163a97e549203bc4471af617a43b383570ab21c7c1be81f300ee058c328829d0382005200ec6dd00390cc68af919d07da3dda190c7210dde0e7a139c1110dde13d2120c11109e9086e1908da284030cc46d141f78b06025c0c140b5816a14749a740a7823a04645ca402fa01e00bc0fb821b00b100be0178049012e0904053854b2b6256ac2e08c6e814f585442891df014e0804168960318b509066698caf176621fc6354201872e2e1a0fbc0972b69029e5db96031961025ea44805880cf14042b683730dc6025c28e8cf680b300bc033900300b2152c66d804919aa140428e8bb9023202d40538c96816b0dc43708d02814f0d8c66a824118e2170411b8cb280cf400c0338059009200bc0118501016a029c0fb82412a8e33cc08e8b9483ef551c69d8b86816b526c1cd9547170e193c5ca40a7aa8e2e82033c02f00b2152c28e8067176d025e6a4811d014d019e024802f19a6140408c83790db6340a02cc049005e016466a961510a2477c03381f71965019e03390030eca0164017804919aa58542b583c7177101668018067016a01640339003040202d40178049012e0cfcafc8bfe840302d4017804900b231ac19e8096816b0d8c0178049016a008cb0a885111460a545d082010eca0bfca1f94db16ed02d6017804906c6159c0118501052a58545d08b8710aa1d943be85050e71))))) (q (q (q (ReplayFast.packedGroup 6 0x13f416245998ace1cc431580ad03cd0b4e2f4853f0b3213c42a68d330b5a008c169845c80c7018c28445998a9a17a429f859908ba018c40a45998bd214fc363854d06921c9c69981610c32166436a83370a121fac30fc51b2771186629f82ed06921c6c13483710d1e08ac2eb4609a8120cda302c2590881180622e853f0bae13c401dc6c7007517fe2f285eb0d5d0c7e18f944a85230a1424d85c10b890086010829080c7008403145fd80423fea2fac021291517c60108ec28bd3008456b45d780422ae22e8c02117a117160108b7a8b770084625447d804211f22dbc02119ad16d60108af08b5f008461245a98042315a2c6c0211925162e0108c8a8b13008464f4587804232822c1c021198916060108bba8adf008466f456d80422eb22b5c0211615158e0108bb48abf00845cc455d80422e2a2a6c021152d152e0108ca88a9300845ed4547804231b229fc021159114ee0108c788a6f008463d453580422aaa299c02117cd14c60108c0c8a4f00845b4451f80423002286c021163914060108b4a89ff0084540448180421202278c02115f913860108c3e8997008459444ad8042311224dc021185d124e0108bc088f70084665447580422f0a237c02119b111860108ce288bb008457f445780423132220c021181d10ae0108ccc876b008465f43a580422ba21ccc02118c90e360108c36869700845fc42a986960aa20b9c3790aea105445387b51aba05cc120c6d504810cc62ba870c8647145c266430f8e461c940c3430d870a431a168d32b0d36117214ac8770412082c7d44163804231945d68c8b02c6333213ec4ad073209f419883e922d509f61fa8fac84cb158407e4093812603740728f1284770d7c13e8327043908b61a486c70a9e19cc75740d380420a1461f8c251896153c06940cf8d0a123c067846a83ef15e42a241c98a9e21ba0b6c6db06f242aa0afc36d276d04260108108816b0bbc11d40678db6147a02fc02128dd01663b1891680a7053c444888b11461f849ea8744804b228c1914021a006160c0c1802100be01640fb80b500a6057c02f8b8f00ce2e042698021004a01620afc58321c2008402f805902da057c0b680b500a6017c02c81530b06060c29b81712a8e31d20b6c0b500a6017c62f850d0042017c02c81f7016a014c02f80210a6e31f42a5934f18b20164269802482bf152c0b640b58e0e057c05a408d8d4602320b6c29503ed02d6010805f00b20794116900f0a6e02d4011864f1736403c010805f00b2014c012c68509121074012835506fa159418181bd282221a412680cd065e0a046aa816d0b2a1cd4ab881c9102d08b602f8059016a054caa3830c83ef008c0f2c6850319057e0af80b481d7551c54740b580be02d402c815303ca05c407541e585a202d602f805900420794807853703ee11cc20e8685178a513c011822d016a328a116c05f00b214dc0fb841d08f6333c23980210d0a014c2b28025076a55c439a81c883ef14dc02f81f700be01640a9850d0b1a21448ef830d0a6e017c010830f178907de6518bc504d20bb402f80590aca1ebc3da91df0fc22144116858d199e14041d98265004650dc60894b701f60d1440541e580be2b8c29b8b0083930c0c0de81e303ca103440940a986be054c373868503e60e042e5921303920e94155821e80930bec3ca403b85f60f12010c03b0092017c5bf80a916fa057c010403ba006054c0fb803b0619057e2a5856d071900ee0af803b06ee152c27f415f8092057c0fb8527201e1b3412c8b6a8077054c024805f00762e3c02c80a9178a0b44186415f82a6017c02c830d009200ec545842b0092057c29b959882bf160c2c281828093400c054815302be0124aa3802100be0b44627415f82a6012429380530152110437d87bb1156585c02f815f0a96096460844418152017c22082d12a8e2c02024c049004502a605481f6847b08f418b44498b5e008a220ca8b1596152c0af442b85a22a62213c68528d1101ead1934887fb1b6c3708c8487f71b6c3708b3e879712241e543bb8e7e14fa1ccc4fd09e105361b5814c864b0d5ca3e42b78ade101a13cc6cd04f10a160108c1a807709ec01d42838ac2199207ec51301f901ce1af807284df0a143a641fdabc200120eed1df2996136c32681608397072c1058fae839716a487b41a98bd21b4a0a6c37906ea30c2094ca8514ee34ec53c40f5a8822a82070c685289d02be89984db2285014e2c1818300a609ec304803a80a7014c0fb40a98b060532029d00f2006014c28085870045014e80180f50a9609ec01d80530ade162442991e3015209b417f90311aaa1b0c088872d0612567a054c0f50a96014c2b7858910a6478c42891df200615940a9827b0076160c73d810d02e2008c0958a131b5609bc18480c1015e1cbc396863b0d8614ec19285190996133424f83bb053a072a029d00321f6054c07a827b00760df41a8805304da0bfc99d8e7b021a40c405490a5296a1b0c3658d5501c21e440ef84410912224c31d828280a709ec01d837d137e014c8018b9d05ea161c37b802302560474370830520f9014e07a854b0ada162442991e310a2228c80181dd0e7e043473d85831dd22d7c1a6934700a61b0c31d85870dee008c29d86db064a2e4c28c847b099a11248d140f58a1a03d4801812905fe09ec01d826d21f6) (q (ReplayFast.packedGroup 6 0x4845a68501034e2d0417e875906d607bc598833d2a3217043fe8b490fd2432c0da830704d2045c19b8e5b0daa08e41868b2483df04845a685c90a01048658381ef168214041028b49048206d4a208b4f0d6249fc30987610af60484000812b1bca155453d824b1fee16fc74e846310c509061028b4903de2d042808241169e1ac436a8255166209e62b981190a0e0bec144425583de2d041fc85008497140406282eb164909061029547169108162808511040908c60808254841f09840da42058a0215dc0f78b410ed2342c5a38205169e2c1c10781b727b22254403852b1ad5083e280876914f62c1c1078b25018a4da4448866b0daa123c67f8831288654da107c2930a0108160f78b4106fe095428041ef83de081459241ef83de2d3c44c850083df07bc583420584b629ea0f7ca7b04b62c940f7825d036a54ec58b41f98ae213720f7c72723e2031a0dac1b518fe2b442c581ef191a069c3b38c8f03f22ce45c9820517c21b3464380bb0cae1e9c8ef848f1d5e35b461080c10d0a57c435681d9049d08162c581ef277632320fcc1b518fe05e42c541ef836a31fc2c581ef02f22ce20f7c34f036a31fc568858b03de321c39987a70f62477c450876903f230841be84f324064f640658c5317c218ec0f9828e83f306d463f8ad117263abca448c8e83df07e461081b518fe162c0f78c8f0ec22e4c56884870b9e1ed47298177191107e60da8c7f03de323c175858a83df2e4c4a8858a836b07bc64681b5191e2e4c1a183890b1615d444b906508b614b41208c88836b06d456841ef8b1607bc9dd8be083df097456841b58b16096c44c8c20832f58ac1df417586ce0db4647411b82364eb4664411b8db61b8464740d38bde14e4260841f077d030e13d80c301920a4425693410192126c2f885af29de132c17c86c706921c9c13d8e2d111a034c3ff85210fc2081447782310ba10326a4480c38186115c06485c4815b06d42e287650b7609ec05680c9aa8e054c25680c901df193444a40c99012153c0b884e0818753bc26540b585a605f2056c28509961d94a7785ba81571b741b9871d05de09a445187e9016a11643a182bb0b8a07bc9fe409d852e0e8c22840638ec61f6a00fc18300c6007c3b28492803f018c249949b003d012690d8542803f54ac03185270abe018c2ae809d0d9a007c04f8562803f030c031809d0d9a15ac6bb80ad0092007c99f80ab04b21712055c56b02a61b341ab871f06fa0ce40fc80b9015615ac9d3864906ae092c24140498ad635dc36193a70c76054c1a282ed04d20d5c38f839101f603bc14587df0fca1f9c3f487d50f4609642e2837d29120ce423a81ef0e3a0dcc02486dd041e11642b685c70576065c315811b0192352a061c15902f9027636683570bd216d4169853f09fe09a417680ff068e1544a83961280c7159c0c184d92936027406185750e7e018ca9581750b5e0964299417585ea05d2031c5e900c614fa0bac57525121eec45587b70f42045c1bc85ad0dba50842ec409da93609e40be80ad274e19241be86cd06ae120c33f817503821884126809d03cd17663a480210cd637c2061c17d2912161c22e8109018614da26cc4d9291211822b3c5670305162613085368acf1d7c3b2846109b309842c444d586e2054422c81ef2a0508fe197823e8533135426c82990ace3d9a053c5d9014e32422d8c5b10be5190e2a493d90a8d07deaa7851e83ab155c20e81f680a31f5c0ea805123c9071e31081c68c7f425c3de905c8c6b123c23540f38a22170c07993b087330e64363847a8c631eac3f186c70a8518b637893388c530d2c12c838c8c471c7438d84608c3f05c42da461986022a0a2b3c4d907b63e0226cc4d505320fc41ec8f6885330fd41f9829889ab1364a2c83f707c245ea1f7c4d5226d00b62b3863f07de00b22fcd12d227e10bc7de45d9814e045c5d94599a2863f04217912e8ad317bc39e45678c7e159c1f483d11ed1159e7af83dd22a9143617d957a89f315cc02544dd85fa1b6c22dc36d2c3d0af617d82bc87ff1b1c1e643fd80061d9c22386c9093a15dc2ac93f70e3e151408f86f10b850f361a189290a5a187c3ff43bb8ab217e2199c7830e9d0cc602692ae858b0eec1fe8cb681eb03d454342bd8ae21b6c2838288836f13e40db8b148573145415bc48b066106de0db878d0a190a862888806836f2c0c58d817b2912551c59041b582120a120d8c4870aae1c2c5d5414f8a0e053a0aac30f0a89025e0aa8097028a050c79041559e6641ec0a090328017055417280030c76054c006800b0756383c72c41a5872a1aba068c333000e0a82061c2c50ae61c7c2248425056e159c0a980d10aea0bb408b837104d20b4c06181b105721fbc3dd816f018a115c0df81c10349030e162857502a61c7c15b84d10ae611242b3849d0ad20bb408b837104d20b4c061842b0a264bec0c981b50daa517415e81050fde1374a1b87bb0d920ffc0b7920d298d030e237842505da045c1b88269284211dc3ce91df0fd205bc19b82b90182031406186d50dbe06dc22b84fb0f9e231c12793011036110405c845b079a027c7e441b58ace054c068849d0a264bec2cc8193071e0e5407981e303d602b410981b50d6a18d2162c2ed022e0b4c94485090f6e1b543d082c52b7e017c36e849d0bb210aa162c50900be) (ReplayFast.packedGroup 6 0x11ec2a780c7036a040408c858303d20e5c2154101a9e605ba063c0210026152c08b8d33239a05bc2c1842b0f6e15fc080875f0fda1822025c4450369007603e8b9e8027004ca59801c8027012c0098c3b04b62bb200ec01d0226012c12d8b74803b044c1c490e1018e0484025801d0812354412e825b0481007602580130236045417e804b21c21d7416c90cb04b606d400e8c388237012c00981150096438416c825b186630e40e48c1682272a440258ab300262bb4870875d0712095c55293bb15d635443728408818f012c1a0811315660da408d8aeb0c72095c56180c71549046e025811321c20e249dd824a8227044c0da90e104d6012c009811584b630ea089c25b05e60d9c025873b1865031e14781a10d0606d2025d0e11132004c025825d15d9012e00990e1009622645fe404ba1c2226400990e11762012c06393bb0242004c634836b0c72333a063d0e1002600d42bb800102a6156c1af8511093a151421284eb019e0a02025d0e1002600d45d881f300020d643b8812102a607ec0da82f102c6333c00ec3430096146c1994013818e0074009825d16c5031e063801304b6007412e8bca818f07bc00e91f9018e06d400e868503de47e447d401d8512004c0f7811318ce2ebc08a812104b630e400e8174822b044c0f78baf0512319c0008153022a30e43fb820e822b096c00941138226048408a811b26f606d208dc115022604844e487fd1146352408d411586860a2408a829103690456144801303fe096c08a4291818e2e12089c36d21c20e2449087fd0ffe228c089428f86021082144c77102420cf400981ef05122ebc2ba825b009630e405481b485130db43b881212a321ffc8f182892b3a553c5d44289867a0814870401383de4384575834300262a44102c36d2a321ff445182f7071215d42e08d5d051214b2009cac303de2bac468820509a62a4408d82fd00260482102c1ef15d60d0c1c4820483df43840f7833f051e4eec552428f83de0cfc14790e127762d8a147c1ef21c20cf419f826104b606d49dd8bd7086e2f2a0f7c38903de08160fc840883df08148704163a776438208dc27b0042156c1ad815300020e242048577021a144424e82be81e3046c09586f724324282042d54718c501f603e81ef02c602140788577093a14446b587a7051d01f60f78163010a0a4403e8aea852307bc0b1808505220a5c03ec0f102e601f214bcbfb052630e2148c57522e61eec45587690aaa585c1508160851f1d9c05f8179024215446d193bb17ad03c6aa38161277603c20f7c20f02c6021414588950ffa07bc147952517d64eecaa78caa851f0a2c3d3828f154a2b0c56e861901f6043445e8120851f031444886d50db6170c20441ef82c6021414587fd051e30ac55981ef17961f04090937b182d0a3e042828f086e0452147c163010a0a2c3fe95252a762faa145c57506f2477c45194cb0e8a585c144c1110daa13d42044163810a1cfc1a58021074a09ec144854b0f82058c12d87fd05360e32144c3a5004215d4a95847b0a9e202444a91df114635b48b993f5018218dc1c64085810a229c3da828902cf15d41d29173071a4f0c0b381bd03690a2604287b529960444453857506f2585c3a293f50daa1b7433584f5036a10240509173118630d2042c08523be1ff414480212a4a152c2d681b5074a07fca028628851302143d4865702421eec455857506f2585c3a280230daa170a042c28923c64f646b680c10f52195c0908561085215d439f828b15d645cc61c81790d0a123c65590ad051e319c73d810d2b721444042428f8f8234ec3fe82b1198d0a2e23d80210c8a5532144cd6d01821ea432b81210aea1c9c144801f074a45cc9ed838c8513532c08884ef004615dc2de4225818a0dd4729816f02c2045c86581b482eb06d400087f702a61dc40904115982e08445eb4113882a4edc20440f1aa8e2fda042c389006a0de4a50840880fb05e40904035810a048403e8cad05fa00d466794ef18d22bb42a9825d17fa06841ac80f101f618640da8175110e0a7c70586c30c76025411240f199da096c31d8ddd187500d62158085024201f4656876301e20d0401a88bd02b6330c43c8aed01362ff201ac11318d203c4215855906820bf43d587a90fc61ffc576838b0622558c361873906c200d2089c0bf0ec610aa078c42b01fe114c634407d810a04846648507085601f463480ff068e0bec5d881192af605243bb83110f3e333c3f0880b088d01f65d88aed010a048466481190ae603c40968c3b1ca61ed43d4807d017e333a03ec12d18760dd41828e0721922ff407d807c81e31da42154085885602140bc8cac810b33240428ccf1aa22ec2042c42b15da09749dd8bfc806b09745fe401386860db41c587fd11464fd42ba91df1c9e14b43ff91e30f5251ac68f90d710e61754362803501e2045408980850db218bc00942558a565792125cadd154a095c55941efa5221ea43ff834103de38b40da424197964eec61c41efa5221ec445087a711460dac2a8825b071a09741358bcb18764eec2ba93cd18721cec381934a82432c1c0f78b4f02422d34280824116821d9c1ab8a7b277606dc12c8b252a1a04b40da85ad166109060f78b4f05fa09840da857502422d3428093bb036e0cfc12b945f164a0ebc3fe42058ab21d8c15041ef960e))) (q (ReplayFast.packedGroup 6 0xd4c1be833880f701ec0014097812e0482089c113017b02f478241138226039406f8f9e8227044c0a1814882273ca40718f00812f044c04b4149abae577a09dc25d179904de17e823280d30bf456f403980d200e2097c5a31aee4e9c2c8871f09561b2431981c681e3011c0784121812e1c4c09b813b1e49046e846811b026e050479b411ba0ae40dc09d8f28822b09f420c8002822704d409e81391e550406218925e81e704ac12840f1a50615a41df40d1800e42e421e84b4819303242dd406780ce0282063c0c71f5608247e640c7840e082c86e40bd81ca037c7db40b9859603740718f98816b105c14c8002813717e47da842d1f6d00b6209802d00050216084805380a6060a03bc35b26a208ea029c08508ba15340298077016a026c21b85d68137014c0be8e7b01120d6c03b826d05fe534c086809b0046054c114817120da1fe405c40b580a601dc17f817d06b6054c29e810d01a1026e2a6954708ba02160c5805280fb139429184e280ef060c03b875f00ee01f434093f280fb17a402985fd02560bd4182907e80ef11742a682610bd1014e0c1853f02fa054c05a854d06f6054402985d706ea522422e80770e3a14d41a281f100fa13c43638303062e180444a802310b2187a03ec0b5073605f203bd48900a605f429f81530b0a13c4300802300ee20242a7861e80ef14fc0be858509e20d2438d948908ba153402985d706ea054405a837b112a477c45193f5060608f46b6405380a61d7c22e80b5280a1532029c17d070e02d2025c57302d900d61c78393067100861b9847080270bec28386db0ae2014a001c003002605ea001c0bd000600846bd863b034e026c0258ac315da16b4aa381b5003b0ff40504003804202f422381a71af61d9c04d804b00261b2400188790ca200d42bb85110b864ec4378930125ee065c16b40038026048400e80bd0006096404d8bd70d9a23645fa4003804202f40d3809b0096004c090800300ee03fc634807d18c101de00e8021002604840ae82a9186601dc5fa40358026048401a837900fa318465e80ff0a19000e05e8021034e1d9c04d804b003a004c0908879000600d41bc80c701fe0212063c01302420aa45eb850d17ed000e01087671af618ec38f857702ee10fc00184b4817b026c00e80210026048405e834729da03fc17d815b012a03c41548bfb06a6040461c837d03e64874406821d032a084c13382870fce1e8c063857701e5040600e8013024202f4a768da30aa2330417d80ff009600841ba957b198e1da445f40f1803a004c09080bd29da2baa05ec09b158600843b4809b0026048400e8c6710e651d463080950042155402580f10a22318c08c84870bba491c254954718d20c6c05e812b1bc903c604d801302420074633947518c2362c010409b813624cc3b480208137012c00e8021002604840da809b01f651ac07887610ece0452078c0130242007404d80fb28d606d401080bf01e2044c57587b702ba1e8466088bf0752331a078c0130242007404d80fb28d602fc01080f10a222bac0ae8d8b198103c60098121003a026c07d946b017e06d40258ccf26e61eec45583710236331a04dc04b036a0dc404d80f1006a040405f81611c421eec455811ba76e00d2080c1b500421d9ca20816081e3026c02581b506e200842aa801d002604848f28511093a1b3c07881150aa621cc16180950f6a045c0b780210a2215542bb81b50096060408085a52be104561308cce8203098457640f18a22155424e84c90aee05dc9d89301090e065a04dc0210ec2026c8f286d10469026e358835126521b2c13883050549012e010801d002604840258baf01e22ec44398095069e2a44399809b17522d8c358927f0c2604043298baa82031ac42aa86bb066a02f2078c73f003a004c090804b175e53b45c2834f00421da45488733175212540bb80f0809700843b3804b017e2e12025c0210ece00740098121068e368c07f855102b62ea443c810116c50076025801d022a2e1200ec01d0042069c02587a71146477c08a8c692996357427781110daa13d4631411580421a1c00ec0210ed20072089cbaf025e30e41128aea803b522408d87b11142004c090811521ae1b0c025801d170a2a44096830502262dd412c8b6281e324cc078401d80961e9c8ef87a90042004c09084ef02e600746314115822a333a08dc0210f0a00d208ac04b0f52319c00e8bae82270684153410181362a42063c0130242331c283814902322eba025c013024253c402580210ed2031c1ab950c818f1e9c8ef80c72912333a063cbaf004215543b484ef018d012e02581b500421da43d587e30f42004c090855501fe150c1d486c3088e031e1508cc68097004c090863103690086009817c803b09840254013802605e400e83a500420e3412c959d0695008600980210ada031c0da82611a6610ac1178582818f004c2b68355280a54343af842a8027004c2a5801d00022e7c20e8113195a551c224401d8202004c0638113003a32b2089c013046100760098101003a3292080c179018f004c2a580c7071a0df42b683b5004204042a78113069607cca7d86eb0855044e1d281090e4e004c2a5839910b222548ef88a302ce53ec21541018026152c1aa847b046e007a063c3a5076a031c12c834a818f004c2a5856d074a031401083750b0a) (q (ReplayFast.packedGroup 6 0x3f3c06a8053000616848c9918303be10bc01b90e48007000c02982350f15000e89c83a7231e000c052c143027a4154052908a8187088402bc05701862abc3ae80528187030c55182fd00a62a1c07382d31559039e54380c315460bf404680a100a60a2c3fe945f065a0c54192405781862a8c04680a100a6039cac282fd00ae2abc1b6838b0ffa0a2c543405780a6015c0bb40e78186039c0bd40f5854e5492073c0530ab21c7c0618aa3011a02842bb815306c64e9c6bb8511093a02fc364839d0a8a2a7c1968a87023e165c1028aae8187014c04680a101862ab454381a7155e098455080531af618ec1fe40c3811a0284543805301862abc3b0801502ed030e029817902e606da046c05301862a8c0468a9f0ed224cca4480f5155d030e0618aad1aa22a1a061c0c3153e014c1ae80e71542242c557815f11561eecb018a8681cf0e7c54340c3867a4194543408d85f6141c046805301862ab40d38aaf00962a1a061c2fb0a0e023402980c3155e05e4358817f036d030e17d850727d20a5a046c0530d861b1c2238aac802b0054247805309120214246807b00ae0dcc04680c3060605f41aa80ad070e031435186a10eca11a40f590b90386039ca298f1d1e2a07ec78b40e7891e014c042848900ae181475787b504b20bbc15d40c3891e05f42478057010a0bfc247805300ae1224042801506e602b400f83490e36030c116408d891e014c1b98015010a015c0be80e7015a03140b3808d0e360d240618222811b0d542478053091a01ec244805708e6007c1bd950d06061a843b281dd0b6e118404685308447123c029848900ae088c116c587045a1632111c355091e014c2448057091a0deca8683030d4207743028eaf04b21ed4175851e83bb088c11084e9065e074494a82dc82cf123c02980c506aa0214246807b0912015c23985370a8e3abc0b5809f0f6e15243d083710b522244a8683030daa1a84111822103a21f1a061c26905da059a056c457050a02b41c380c3003d039e1b9848f02fa00542448085091a0254a6793490b0a01b4037835106e600542478053091a01ec02b84730bea0314073816b0f2e477c148816f0afa045c2c3837b060618b44334015891e05f41b980730029023604f816a80e71a142468387037a0c0c434808c802b0dcc0a98561071a0e5400a86850d4e1a240eb81c7049e1c8c24f845e802b015c2478489010a007c1b9835505fe12342b0868510d2028c393869f00e60df400a824d03ce100c6e385ed05b501ce247801f0c76014c2448373071a0e5424683550ac21a1443480a306fa1c9c02b808500f607040398dc70dea06a439380851ee63e44aa68f930562077444a438d891a0dcc1aa85610d0a21a4051848f00a61224042807b00ae536c35182ff05f60dfe2348f4d1ea607ec85c8f4a86e7123c0c1415782ae046479c4371822e08f4aba4057891e015a1b7c20b1e050c5e89c83172261066e2e9819a86c31d2c967920c86a316ec061828481474d24051434b83b2093217cc2f922d10c7618e914a868f00fc1d84003868e08ac001915a868f3dcc0f88f62841f083c8ae8f5b04564542107c3470006083c8bc43479eca07c47ba4185847a1b1c0c2405b80b62fb20b6c6cf02d90d16796821b1e4d0cd67ab9131046e4512189c76d060e0c4a199cf83043a461a080c10103de08747b141019ee608dc8ad409b8bf2040404d432586820cfc0db431b9fb246dc218919c842b3dd410a8f82862f083c7ab4313825641fa188c6c707890c3624482f102e10bfe2d485890ab90afe2af80850aba11d400f80218dba1b1c1a48020836b02d42d282bf036a08ac11791ba85f33dfc107918285ef124428b83b3081d0bc6af38d94836b3dcc8c191930b4206d48c742ef8a3e1524175d1e32a9d0b661c3817c85af15dc8ef84e71ad90b4e15389288597038c7ef42c385860b2c8128213203d0b2e0ca822520350b0e811901d043640aa15fcf851f1208947b94131a3ca04c418942bb8a6209642dd83250926501423042b18a6e1b1c23040c981920a12154c1ad00a500e63058038854b183c35a939b238a1be2140c25519e104ee954828080b7147c02d8c05113204ea02dcaa70a3e1554152876302ea016c0fc8bff0aee1444031823d00f606047c242a785161ff2152c5b90a3e0db41c482fd07161ff41458b6485433e1c8d3821d232106ce0d982a1226a136c8a342a189ae0fba031c49700c50a6e7868f07097a3c0214cc17900a50a5e0bc81b680c7145403142918ade11d4abf8456851f184c29c42898aaa16aa063c1fd0396084c0634287879e1872140c3cf08f909f61e783ac84e30f3c1e4400387da000a125c3eb0005090623b8002847b143c001423787d2000a11ac3e7000508ce1f980028463140c001422f87c6000a115c3e1000508961ef8002843b0f74001421b87b6000a109c3d90005083e1eb800283f70f5400141f187a6000a0f7c3d1000507a61e1800283930f0400141b587ee000a0cbc3f5000506561f8800283170be41ff413b827656ca0bac453010905b61dd808482cf0dbc1154163861e218a087c5e508f1006600c810e82bb10240d3816082b70f94001404981fe0dc408b80490a3610d2024c2fb0092086c38088e48293024420493f702c102ae03884fa8043008428d85250e5a02ac44a412183e6) (ReplayFast.packedGroup 6 0xafa051c59329be094a042c4930093060c07a817c8043060ca448183004205f400380f506a60424ace80a901920e1c18180850aba11d42b184930d8e0bec1e2854f2a9e008c44d87a10efa028c024848d0c5601d442281a2809312dc17d80492666186c1bf40a38212060c2ae802105f605f407a84930d8e0e1c1818007014608f438a814b0daa044416840a3891a21b442d80b8810b00840c1817d01ea042405480c9002a031405580bd0156028c315808503060054010817d060602a4ace80f50212118423782b105f60d242a7811b01721cb403f889510b6477c14840ab814618ac0428183004205f407a8109015203240628015070e0c0c2fa837b1a4e0d4cab7884528a64a3c31d86930b9601d415580231b32071467d82e30f6a1b548f188912a9a1182051c08503060054010830302fa02a4ace8007014612dc99980ab08de0bec1208f4e815700840c1817d015255bc25b933301be15f407a81090192031400a9369112219ac36a849d01564bc206fc18302fa001c0118d990a32055a051c183004205f407a8109015203240628015014602f6a239368814702140c1802102fa03d408480a90192031400a83032b3a11bc17d8241202902160c1802102fa03d408480a90192031400a83032b3a001c1a985370a76151c9b4889111e251c43358895004616cc03a824102d602540428f19033e3d0403780a2810b09042a784b726660efc05e95cb0e06430203ac57d08d618ac42292f08043060ca44801f030604240be82ff2b3a01d404280210306007c08482ff02fa567404282690daa013c0118349000e044c08b809301b31e740a584fd0c95024e08b87270e3604240c1823906a20df426a40858306007c08482ff0abe16342c3854f101222548ef8eaf0dfa16ba03ac01f00be157c2c685870a9e0664404405f803e060c01083370a121fac28d91ac809f0424089818309a617f4095805f0dee1192010c02108e9004e00f818304c20082003c179000e03d40b0835501b2037c02781330232042418184930a4e15741a686c700264c9423a404f800e040406f80d902f201e41818085012603fc7dd8075009d03fe1aa88748127037c0bc808506060364003807b00f205a40b28105091a024c09f80fe820b165444192db037a1074242957103c5040606f830300f6123408040df82f2001c03d80e5025617f406f848d0f1d037e37b805f091a424206cc179000e01ec08283030bfa04ac06c848d00f218ac0f380df01ca3e9c10c81a481b3001c181812b02f217f403d81d7091a03640728ff5072a4ba4356410580f61234082411385f60bd42d4410582f20214003807b00f20d54315932503d6044c08d813f023e08440808105110603fa08fc2fb05fd046e0f68093017a211410c889325b9044e03c81390bfa024c05e821103864b72082c10502ca36640d6410180f2037c07287891f4d001e003851300f5001e0bc81090202047c03c8303000e04ec089804f037a2102027c1e303d6013ca014113860601ec03c811b024a044c96e92db037a5422089c48d022504ee08f810100f605e408480f504ca0dec1aa815302ca12740c992fb27de0b5437886bf061e0ce2003c56502a60e1c09d8007098504ee181846903c6189c308830f09a1040603d81790201047e0bc807b023e04062468100823f05e403d810901ea047c08d9495094a0a0c97d411b80f6123408d411f80f61e940c9411b80f2039408d410180f20aa478d8165028203fe06c80e51fd503d61aa87270eca05e4a86801e81cf04ec13840d5839610cc02d40a5a382466411291c680d308cc109815b1eb1011608082f8806f01140298769006e1e1454680a10e7e1bdc03380530ed2047409590a0806f014c3b48015006e014a022c0530ed2011400a8037aa8e00da022c0530ed224cc5459203113e1dfc0348045151101a6029876912662a2c9018895114650fc3c280a0808b014c00e80450c8a0a4c02b404985f60612022c15919da571407f84a2803b007456f804529122bd2022ca93008a2bcc024826115a5012600d8ac5003a2b7c14c8a7d04062a4a022c01b158a007456f868700a500761c48069008a007453e8a9306820e2402982a728bd01160298af504d62bd400e8a7d00362b145498ad305e60b84050804502da2bca022c01d14fa0d04549945f0ffe1054029401d80a62a4c17e801d15ea012457980a50ffa517c19f8044814b007457a8a9311464fd43358575279a1b548ef8d6d0182532c088954726560282024ca9307120b4c029401d80362b14029835b0ab6054c54980a515a6242c5798d5101421444190401b803a2b7c5498053009229f407a8af5014a2b4c1c1801b15e635440c582730141012640e801d9526014c0bc8a7d01fe0124a778ad315e6069c6bd8af50c760de4286801c814b014c0528af30686035427c815c81ab02945798389055a014c3df8117079a062c361874f15890296029801b070a2ad40298257008b4eec553403782ee0282001d13900063dcc03d8145027e014c8c790550b4212f40809182800744e4052918f0006415409a908b00da4a549a48045008e3f3c872915b0bbe09fc01e87c5102200dc02985a1230610bc1a34037806e16840719182806f05f40428547013e042c2a44003a27202948c78043272612f4999801700de456c810936d2236)))) (q (q (ReplayFast.packedGroup 6 0x6c611e91b9010a47220d6c22f04363ca2098d193032e3dca077d06516d9034e06980ef1ee6084c7bf40ef846608ac8c140d3a34a3e1410e918e811f0db414f400981de036424e8545011e01c43c880d3001204c20d3d19722ea07c48df41a5a10607bc84941858bfe0efa0c0cfa31f4e07bc7d240d78d3a035a0bfcd5b060d035e0598085023e1f7401040d58166021406a843321720694010831b01ae069c10d818481af10cc0238fd1233e0014106822101ae015a06ac18101aa021406681df02fd035606a8181003a02cc042811f008e035e999871681ab060400e80b3010a035408f8047034e035c99982c2834f3f2c10d8fd882ff072c0bf40d5819a06040598085080a077c06a41818166021403290b9019a06020d2c405217202cc0428215034a3f44002919f041a088403d8056834b0ccc10e84311f95061621891868303031c0bfc22100b5056e07780d90301047e0ad817e80d34ccc08f4065841e01a410780651eba07bc7b341838166470a032c20f043a08dc8a9403da23244d486c90512312463401e885f00c9035611080d482b7056c0ca818282b70614109815b22a906160c2915e833306640cf81a38496464a0cfc1fb03e246ea0ccd15b027606361129170830b07c48bd418382fe0894125915082d3228c9fa866b02d1022605d808923b505fe0bf915d22a6086c8b5417f82fe45e40fd919c82ff07bc11a9184800f1d54003417d8502001a0bcc2f7000d05de320800680c7018c00341738512001a0b6cfef000d05ae7ff800682d30b5c00341318262001a078c0f1000d059e1458006825f04bc003415f84aa001a028c051000d0576959800682af075400341518362001a0a7c2b9000d0516191800682870adc003405980b2001a0a0c807000d04fe1498006827b28fc003413b8e0a001a09cc4f5000d047e46f8006823722ec00341178f66001a089c177000d042631e8006820b47940034101888e001a07fcd0b000d03e66c5800681eb35ec00340f3a4fe001a077c577000d03b628b800681cf145400340df8af2001a06cc555000d03463b18006819f1d7400340cd8ed2001a064c767000d03162478006817b121c00340b98b4e001a059c5a5000d02b62ce80068157166c00340a38ab6001a04bc557000d024e2c8800680eb180c0734053843608bc7be4031800e00c41af81f302a606f444c805327661c8c35e8339048e091431a405380a600c40df81bd00ea024c003835f24c20c9c25292fa8127001c2bb923f262d01d6003851100a7001c44c8031037a007c1af807524aa074c0e780530b42168c3e840758062024c0de812b037e007c1af8327012e028c1838074814706f409581c103a2377415584a704ee4d7407c4097812e07041558ddd03a621c4003829d051a167c3544097894e09dc36084bf01f1024e003889926d501d69ae8096806b122c0034031806a007c183807503d618ac01a801f060e01d40f5876d01460d7c01880ab015a1a7404940ad9eae452411991448157001c00f8075014600d43b68307006207ac0f18153015604ac3d2857701a2093c34b83168157001c2d280aa8063001c01a80a300ea007c183809703c63bc485c855b108e21841278031292902aea0e8617028a58b2051c0070b42001c03a8035003e0d7c0f9876d060e02ac77885a30146001c2d183070a2a03ca055c0070a2e001c01a801f060e1db403a835f03e6156c0a98085015602cc71a80010b2212c42218334815707cc051c0550669024e9ae9206810b168c0034075800e01d428b84c50106033c0034075809e00d42628075010a517403680ed04ca020a042c05f00eb00d400f81f3010a0c1c03a4085870a540203ac01f006a014e3b6805280e71444003405fabf6001a029c40902561bdc0d9404fa776001a024c5a1000d00d61c09456804b491c0034021800e168c00380b508e606d200fc179000f001c02940158daa08f438a40139f1a46bc10e9196800f060ca4480210212004c1bd80490606007c012817d000e00540568685280a07940de94110562110429b846f01460bec04f8fbf26163d5200ac1830026007c181837b002a522401080c5006a1814197889126d21b5433582df21ce11aa01ac01f018a0dd40c1801305b2349c01281512912012431180210212013c000803504ce017c75793690f6a19ac0c680730a62554429d4073a3c6008408486432aa207da02fc18329120084302404f803e031411481830026009418180152912008403a866b26d21812012c04902c2060ca448109004a013c17d8536809f007c0c1801300920424a0280c9018a51c2012c01f0306012408480250192394c3db87a1030605f400381191ced009600f818300260124a4481090d0a501446184610a6e1b5413c401f8026060ca448109010a157423a86c705f6007c2c083110ae20af40a785c502220094444401f8212157404286c700420bec009801f061a158a00fc1830042149c0be8007060601241bd8015021209642e28685037a504431280a3019a08fc8a08f550f22020412040138306522408482ff003e11d4009855e803f007c39381832912013c0b0805f0b0e03bc0108533003e4f64186858c80bf007c3938183291205f4027816102120bfc1a48113000e09a402f811701261b5406c4015830600540108527291209642e2817d00e6) (q (ReplayFast.packedGroup 6 0xac00980c500b2077c31086ab0cee1a04195817b040a089c13a822100ae00dc0fe811903de06041059080804b0364006801f004a39ec015802d0026003400580c5008207840ef805b0d5604dc342944304e901060098058805b08c406a4025803e002c06c8013001a03149a4806b24fa11ac0dd867d004a4bb49ae84ce804b007c9ae80c5269201ac93e806d00de533c020801f039205cc04286af03c21fe4171876d0386136c08c80af221e4bac80b4013801a002c062804721721f749998083077e06ec037806d0bde16c4009801f004a533c40c835f00aa0c7419782e7060e0434add40258016003402383bf0026007c0628405010601b499981bb0b62060c26d806f01b239ec01584bd10ea021428283128027002c0068405008e020c06c87dd0ef200ac04280c50d5d003600580c501be4be40359333008e0092005c0c5005a003404b80df2962107497c869108aa002c1e5400d801a03140e78064801b00b406285e5255e00340298621061e0eac254801280a700b42f295b701b203140f9802b00460584050804f056500ae118814101ae0352009c0d90976007406f80130a890076204810102c1004e01685e52b6e02140629537005a108c0e385e52b6e021431084bb21724abc1d380c500261a4400e810b063e1b0401580f302f500ae01685e52b6e02149578011018a42e4009869108d6366425d84fd0056043c1d386f70ea6094427681d700e10076348863b003a106c04980d900ae3b44080826f02ea04bc09486570aa20c62009c01304420232016c0c5016a00b425484bb01b2014c0d9821b043a343c0ab80df0a8a108c04290b903ce07b406286ad0bfe06141318685001a185416790c280a7031405a802d097a06b425480531eee3ab47558157217204cc0f681e7010a04f40dc818480a7031405a802d095208bc6848d0700a6055c85c4053818a02d401684bb032e07b40f386ff00a63dfc16780cf0ded01c60f18071055a0c1c0bf81750cd101c610e81e91e92493c3e587cd249620cc240807105363c0c1248f0e80e3492c0c480711e463d0c79880e9097202642004071840e4d5c25c8f8e807300e49274013802607f410e820906dd018e0e0924e80b3031404d404b80e2018c2ca812b1f7607dc1c482fd022203040bd888302b2016405483a1010e012c12e8a9a80c707dc17e838900e20444060806301ce05ec058830906160cf41a183a118fa2f1494781ab034205bc8fe823b0f6e216c25287ed25f6534465140b18712044403181f700e2203c17e80c1010e2f1454d80b10ffe478c0b88bb904ba153c47a8b6d101218ec9478107171d02c654d82fd1c5a0e2c5ce84b304ba08445b64087a8be0dac8394059809e0164121404b82562db458780a91105006e06680fe8017054c005817a802b0bec06780d10036021ca8c87fd1002477c3be804b1772336cb01818b0d8e008c088813903260052025c01b019e031404395190ffe478c3fe88a3019a0bec06880b1176e012c40480230a36036a058d1df018a13bc0b480228037006c06682fb019e03445018cb119662e84363804b02ce0de4011879d1112225494980b1028608f2058c3790aea42ac38c86d50dae17ec2e68139022249c40a5862f00f6126443582868097141c0588cb119662e84363804a81630cf42e081f91771002e09f801f001603dc090806b0a164b7434680b0824303dc005844f0d2200b2032c41100c903de20e81be8017107406f8467003e0544017804d00164b74038806b129603dc09080850d2e02d2090c02f01f212f46918de50266370a07bc01f02a200bc026800b25ba01ac06f8157009a007c0e580b50d2e057a005c00b12960b9409080f702ad02c61be835301624a3c329953105c903860708884840b0784102944306fa1a141a5413f803e02ec09f9484841b086c8dd420586520b32063c0c7231d056e039815a80b7088414a805a840701fc05a41fb8806371c37941f7819e1fc20d1c5530a9e2d4a047cc81192e2cec0478c94833f10ec5db418d818e463c0d1915a818f067c0c640c3a172031c06141f383e607dc7e4822b1e1507de11982131e1107ce7e88fcb043a3c320f5c2411fad065e1508197045e086c7bd41979ede065c8bf41e581be14a20eec065066202d20c6c18d22dd07561638089016d074e8f48681054907168c19193046a456a0d9c1b3043a065c74741b39a22086c682413d8366071204dc09b027900969a4802483a3424c11a9098838741e483b81ef20e904f6042813c8367070c8438197210906960d2908a835b06cc0d69053043a41620dfc0df08cd06b60d981ad032e413a04dc085013607bc11a9192827b04f40df91a8839f021402241cb895203642a2844d2739071679b8f3b04363cd20e1c21d045e423a098c1c50262070c10e8f88838b46a48c1822f1efd070e10d8130813704f48ad821b22e1016e04d805a837f07ec8c14013838a070c0df821d0456004c8cf41c5838606fc8be82330666004e0428012837f070c7b58f79042606fc199403795362a6401b8a708387070c02480b3232e08ac8df41c381663e32017c097005d070642f8248837f02147c641b58952055a0d9c3451e5106c611e81b32319060e0d8823d036a463411e821b0306468a0dac049036202140d9821b236906ce042919a80a7014c7b881972301) (ReplayFast.packedGroup 6 0x19f4006401980164bba007c001001e12940918190801f06f4004800b05ca000c04280010c56031400780811c820452006c0df0006033440780ad00020edc24e81548017000c04280010c56031410140098012109c0004009800a000c04280010c5603148e5801d004600a4012867702ba0ee4147842500321e441b0400781be17ac00180cd101e02b406880010766127421c40058066000e06f811b0003031400080cd022600040028003018a03343a982f103c9001606f80010006006c066804280070004066801f000602ec3a9952f0ef2049c002400380020334062800704ea00240628001019a044c00180670081000e00080c5019a044c00583030005001e06f80c50002033406c80b909fa001c08981610016007c0608009001a00b401b8573023236ac3db92210cc201f426f8a8500ce14741008038801b000406682052666011c0064007800e0002016c07b1eca038c7844001800205ea015c0d901f9009601a85e68047039c2fb401d806a0072010c0c50d510046039805e800f03d406f80c5000e040436484bb0c92071c0768024801307dc0278001801201cc0058085000200441138f728013054c0f280df0012008c118800b0146031405c80cf0002035c010802b023e035434b81df03b207840b29153099a4e6c01e402b80163d9a010c0df0042002405180c50172035c0118231019e12bc06a800b2b6e16c42f2918503621bfc8c5402181be002405180c50172035c01182310056008406f80a3018a02e406b802d004500ae06f80a3018a02e4003801f02da04340b28433002a31bc5c38d5118b50026062815b00ca22cc24e80090043059402681728013037c0ad80a3018a02e401080df018a22cc003862700120142000c07900f60004015400981be01cc73d85e3207d0006062811300e6008403286210d2e1a7400081dd01850006039805f093a4bec062800102a60ef4004846a8057037c03d80790146054c06280a10462011405c81e500421a74062802a808b02140a981e5008a16540084045810a01e40628045255e04c2029d0651535013ea44817a80271b6c0094049898e051425094e2808704ac024404182560104048800501220422020c6f70082047408c8b9d0a0e04ac02180c92386012607680048087007c08e8119160a2e6ca778b81008604d40668305229d010e5cd94ef170251ac3d388a3287e2dc4066812c80831bdc02080cd0212060a020c6f7025618ac0059088807f0314449403992662b32019c0cd02f500a606f80c51dc611ac97881251109007607393628033020403f8028802f0de40a740138a0e468a008c109000b0044002801700920632008c0050092013c0f08011047a18fa008c04f03be010c99981d9000a005c0278049047a463c09d90ff224640b4b19864703fe081c0d380411fc1001600b804f006600440ef81d903c200749c9806b000a00e400c4005a72601ac8c19169000a4484814963303fe081c0098fd6807300fc8ad91172032182c15792eb023200e201fc1ef21ca446c00190210bbe00fc157842900c24af43e5401d809e00440f0801700661d5c00c813520aa07bc8264019a27207bc89840118022005e02a804f002e011c041933300de00640f08057003a12f4029801702fa002a02bc04f008e17bc02b83be80a7460c8c98195231d007600e90e520aa446c810919900a6464a00ec01d043640a482d912123660014029c1c1268500768e3902f224a442482f82490c164c9a00cc017022600640278047010601bc9998055002e00cc23f8053097600743ab811d023201647f69055208607249754059826a44e48a680632221014e02780472666005c0b54019809e011c041801700a6056c95784bd00060064118820d0569015e034804e80a7014c0274055809e42e4029c04700d1005e024804f0cde011c0198083002e01bc05580bd02b64abc85c83bf029208c408e85ef237e463c89190ff249e02943e5924b033a09247f0936d20b9013e027804900a63dcc089800a80a7013c0298045097a13b2029c045043a013c01984bd02664152027c0c501a500ce0199093017a00cc84980350066424c02780532132089484540538066424c029840b080a420c02a909703e2422a02ac0330092424a029c033212601240199093006a3cf484b822b211500ce0298033210637946f380552116084c0da909680ab03b407c403380660e9c23981a48067014c04b842900aa0e9c2398de51bce015c79e80332116016484e860d01be402420e81570bc24cc40c381630d6e428484f86070bb636dc996827c80b30174029842901ca01d202bc05300aa103407c405588e604240e840538212014c79e821d2115014e08484732116069410d84052131013e02490968083112ca67402b83ba0352012c0110092004405980c70166066200cc0230122058405f80188027059420340118136047a006c00b018a03340e2400b818a002c0068011004610240488161014220d40278357056603c4a86812b030207ac05340118026037c006800b018a0364012863b01ae4cc401581e103b2189c3108691038e11ac24f806b266608149a493930022133c6cc81db0d6a074c365866905c6042c3b681c309b604742cc808e8057003401280d7018a004c06c809b0281009600682310016009441a80d5001a03640058025106a))) (q (ReplayFast.packedGroup 5 0x2cba009c0df000600440058085000218ac06281a1003219b4009808b01121a4c23640198022000c066800b000e02440048017287e229c0d091951686153c1ac88a90fda478c1bb8221063e18ec397872906161b0c22882a306022cda009c003010a000431580c50025005e008800b0006021406680010c5607dc0628ae3168a32cca7780cb18be18ec0d081d52619004e16380b68023002c00482290006001c04880cd000207dc1af801115c62e9c659814d1ca6153c3da87b723c61fb43be880918be043400581a10006001c04880cd000207dc30c809d19090046005835f0012000c0038091019a50fc1bb95470076229c4548ba11706478c3f6877d0a9e0684008863b043e4c340fa936d0c3202745c840118016000c0038091019a0004315872f0e520c2c3618451039a0c045c8400d8006001c0488571000218ac1a7873301961e9c31d88a327a60082005c003000e0244066800103ee004400582590011002e00180070122033400081f70015002600180070122033400081f70012002e0758ae2801300240058003000e0244066800103ee141c006801197e6551c5b0400d800e000c04280cd000218ac0fb82110dee0b148dc825f0fb2492c006827b0342066c87e400d800207dc00386f700060214066876d060e451a005c0010c560024342803f02ee037c000862b000602140ff80c50e56001c04880d1019a07dc0058507197632cc9ec809f112a3f445d391df01ba36aa005c0df0006001c04886db010a0344000862b03ee031439581fb0a0e0b2c00940098006001c04880cd000207dc618954716e5001e0058003019a203c06880010c560314004800d000a004498084f7110a03843d2803f0046150401581050c76001c0d080770d8647bc17483650032005c1a192012539005e00c800d00020024062801101c2150400180cd101e034400287a5005613dc442862b007e008c00391ef06ca4c0400581a100ee0ba408b8095031e1b541d3863b083604440b8801b002e2e6c00e851b033e209c013882c803b037c002800301a200340048011000218ac00c801b002e2e6c9808885007e008c003800b0f4a00ac0d0807705d2063c36a849d010a116c185852e8037012c0004019801a000400480c5002203842a08003019a203c06880050f4a00ac27b88850c5600fc011800723de0d9408286c3022e02541d3863b083604440b880c103ee006c00c8ba5002e32ea00cc54f0031006e0008003019a203c0b881f71742005c6594019800603343948895113a477c415816f08762e82007c0010c56000c0428fb9018a038c7ee400d8012003c00c8003010a000431580230052) (q (ReplayFast.packedGroup 4 0x2e004800d0686002a008c0010c560684338808100fe040c11d400f801200341a18003000e02440fc8009001a0d0c00180070122021400081f7002229a40078a9b171e004c00a854f04ba20245b688a100621e040a34013800218ac0bc401185fa0022007c0df000603344078085015a0344000862b018a003c1d98115005e163c0d48048801f000c003809100260044283800e8027003400081f7034600241a1836907161ffc8f18809001200040fb825b15990046006800103ee2cb4a778c1e801f003c004800103ee31c459a8acd0e7606bc1b3821118b1003e006800103ee068c0018009000e0244a778217150a0fec12e8211036d00360048003000e0244068800103ee00340078c7d0b822f12007c00d0012000c003809101a234ecaa38b8c801b000c066881d0006001c04880d1001a003caa38a98801f0024006836d0006001c048857105fa141c0fc86db2a8e0974855830b06761b0c96a8011060209b41648d9f001e05940db4011800603445cd400d8012000c003809101a200040fb82fd178a0f1c1b58cfb14d203ec3db830b074218643f682c08017000c00381f901210026001800701220344066800103ee002465d95471749002600580090cbe38c400240098012000c0038091019a004400b83770076004c5608c5b001a) (ReplayFast.packedGroup 2 0xa8009001e0014000801104ba004a000c00b001e002400683430006001c0488085000207dc174830114d21bdc0958b9d023a141cae840158016002400683430006001c048800103ee014a009c00b001200341a18003000e024400081f701dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39206 : (runProg 6 (evenMask 217) (s39206,get4 s39206 0) p39206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h79 h80 h84 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7087,(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),Z4516,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1858,Z5476,Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6380,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3824,Z7357,(R u84 Z183 84)⟩,⟨Z1322,(R Z4763 u72 72),Z1322,Z1322⟩,⟨(R (R Z2054 u39 39) u56 56),Z5654,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6568 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R Z484 u42 42),Z4142,Z7552,(R Z484 u42 42)⟩,⟨(R u84 Z1441 84),(R Z4903 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2249 12),Z5992,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3055 60),Z6714,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4346,(R Z7774 u99 99),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5235 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6146,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,Z6863,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3653,(R (R Z7144 u64 64) u99 99),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z4555,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z5522,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6418,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z267,Z3879,(R Z7397 u64 64),Z267⟩,⟨Z1354,(R Z4801 u72 72),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5701,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u120 Z2880 120),(R (R Z6598 u64 64) u99 99),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z531,Z4188,(R Z7611 u64 64),Z531⟩,⟨(R u93 Z1486 93),Z5101,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6748,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4388,Z7800,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2479 80),Z6184,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3434,Z6921,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,Z7209,(R u65 Z62 65)⟩,⟨Z1187,Z4602,Z1187,Z1187⟩,⟨Z1954,Z5557,Z1954,Z1954⟩,⟨Z2751,(R Z6498 u99 99),Z2751,Z2751⟩⟩,⟨⟨Z300,(R Z3994 u72 72),Z7518,Z300⟩,⟨Z1385,(R Z4827 u72 72),Z1385,Z1385⟩,⟨(R u106 Z2179 106),Z5759,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2942,Z6632,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z580 12),(R Z4214 u79 79),Z7709,(R u12 Z580 12)⟩,⟨(R u29 Z1503 29),Z5138,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),(R Z6068 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z6798,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4434,(R Z7831 u64 64),(R u84 Z969 84)⟩,⟨Z1773,(R Z5305 u79 79),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,Z7285,(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4703,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u103 Z2013 103),Z5608,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2777,(R Z6536 u99 99),Z2777,Z2777⟩⟩,⟨⟨Z366,(R Z4031 u72 72),(R Z7536 u99 99),Z366⟩,⟨Z1409,(R Z4853 u72 72),Z1409,Z1409⟩,⟨Z2212,Z5862,Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z6676,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4251 u79 79),Z7743,(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5211 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6098 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3300,Z6843,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1035 84),Z4478,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1827,Z5444,Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3564,(R Z7021 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7091,(R u1 Z8 1)⟩,⟨(R u24 Z1108 24),Z4520,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1862,Z5497,Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z6388,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7368 u99 99),(R u65 Z226 65)⟩,⟨Z1329,(R (R Z4770 u72 72) u79 79),Z1329,Z1329⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5666,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u103 Z2829 103),(R Z6575 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z502,Z4151,(R Z7556 u64 64),Z502⟩,⟨(R u29 Z1468 29),(R Z5067 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6000,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3062 60),(R Z6722 u99 99),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R Z7778 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5241 u79 79),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),Z6156,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7151 u64 64),(R u65 Z34 65)⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u84 Z2670 84),Z6426,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z282,Z3883,Z7493,Z282⟩,⟨Z1358,(R Z4807 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2164 106),Z5712,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6604,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4198 u79 79),(R Z7688 u99 99),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1490 93),Z5110,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6034,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3179 u64 64),Z6756,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4404,(R Z7807 u64 64),(R u84 Z924 84)⟩,⟨(R Z1733 u42 42),(R Z5268 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2490 49),Z6196,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z6948,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7247 u64 64),(R u65 Z66 65)⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1963,Z5576,Z1963,Z1963⟩,⟨(R u120 Z2762 120),Z6512,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4002 u72 72),(R Z7522 u99 99),(R Z323 u39 39)⟩,⟨Z1392,(R Z4833 u72 72),Z1392,Z1392⟩,⟨(R u106 Z2184 106),Z5778,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u106 Z2978 106),Z6644,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4219 u79 79),(R Z7717 u64 64),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5151,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6076,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z6817 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z980,Z4448,(R Z7842 u64 64),Z980⟩,⟨(R Z1788 u39 39),Z5419,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6242,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7001 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7311 u99 99),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z4708,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5616,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2785,Z6544,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u72 72),Z7540,(R u1 Z408 1)⟩,⟨Z1413,(R Z4863 u72 72),Z1413,Z1413⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨Z3041,Z6684,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z712 80),Z4318,(R Z7747 u64 64),(R u80 Z712 80)⟩,⟨(R u29 Z1555 29),(R Z5217 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨(R u120 Z3310 120),(R Z6850 u99 99),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u84 Z1039 84),Z4492,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1831,Z5453,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7039,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7099,(R u65 Z21 65)⟩,⟨Z1127,Z4535,Z1127,Z1127⟩,⟨(R Z1866 u99 99),Z5508,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2605 113),Z6396,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7375,(R u65 Z239 65)⟩,⟨Z1341,(R (R Z4774 u72 72) u79 79),Z1341,Z1341⟩,⟨Z2067,Z5674,Z2067,Z2067⟩,⟨(R u120 Z2867 120),(R Z6582 u99 99),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z512,Z4166,(R Z7587 u64 64),Z512⟩,⟨(R u29 Z1473 29),Z5088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2269 106),Z6008,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3072 60),(R Z6730 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4370,(R Z7784 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5247 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2468 80),(R Z6166 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3378,(R Z6882 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7165,(R u1 Z38 1)⟩,⟨(R u24 Z1154 24),Z4583,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1940,Z5541,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,(R Z3979 u72 72),Z7499,Z292⟩,⟨Z1369,(R Z4813 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2171 106),Z5723,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2893,Z6612,Z2893,Z2893⟩⟩,⟨⟨(R Z564 u79 79),(R Z4203 u79 79),(R Z7696 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1494 93),Z5117,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6048,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,Z6765,Z3183,Z3183⟩⟩,⟨⟨Z936,Z4418,(R Z7814 u64 64),Z936⟩,⟨(R Z1737 u42 42),(R Z5276 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2508 113),Z6208,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R Z7258 u99 99),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),Z4620,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,Z5587,Z1971,Z1971⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4009 u72 72),Z7528,(R (R Z347 u72 72) u79 79)⟩,⟨Z1396,(R Z4839 u72 72),Z1396,Z1396⟩,⟨(R u106 Z2188 106),Z5802,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2992 106),Z6654,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4232 u79 79),(R Z7733 u99 99),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5159,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,Z6832,Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1018 84),Z4462,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6256,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,Z7009,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,Z7317,(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R (R Z4751 u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5624,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2809 u56 56),Z6552,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4122 u79 79),Z7544,(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),(R Z4871 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2236 u99 99),Z5968,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3045,Z6694,Z3045,Z3045⟩⟩,⟨⟨(R Z746 u16 16),Z4324,(R Z7758 u64 64),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5223 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6128,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R Z6854 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),Z4506,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7136 u64 64),(R u65 Z25 65)⟩,⟨Z1140,Z4548,Z1140,Z1140⟩,⟨Z1870,Z5515,Z1870,Z1870⟩,⟨(R Z2626 u99 99),Z6410,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z257,Z3875,(R Z7387 u64 64),Z257⟩,⟨Z1347,(R (R Z4782 u72 72) u79 79),Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z5693,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2872 120),(R Z6590 u99 99),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4182,(R Z7598 u99 99),(R u12 Z519 12)⟩,⟨(R u29 Z1478 29),Z5093,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6016,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6740,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4379,(R (R Z7795 u64 64) u99 99),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5253 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2474 80),Z6178,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3395,Z6890,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7181,(R u1 Z42 1)⟩,⟨Z1160,Z4588,Z1160,Z1160⟩,⟨Z1948,Z5549,Z1948,Z1948⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3984 u72 72) u79 79),Z7514,(R Z296 u72 72)⟩,⟨Z1381,(R Z4821 u72 72),Z1381,Z1381⟩,⟨(R u106 Z2175 106),Z5745,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2928 113),Z6624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4208 u79 79),(R (R Z7704 u64 64) u99 99),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),Z5128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6060,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z6772,Z3207,Z3207⟩⟩,⟨⟨(R Z960 u20 20),Z4426,Z7821,(R Z960 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5284 u79 79),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,Z6985,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,Z7266,(R u1 Z90 1)⟩,⟨(R u24 Z1204 24),Z4688,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1976,Z5597,Z1976,Z1976⟩,⟨(R u120 Z2773 120),(R Z6530 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4016 u72 72),(R Z7532 u99 99),(R u24 Z359 24)⟩,⟨Z1405,(R Z4847 u72 72),Z1405,Z1405⟩,⟨Z2199,Z5810,Z2199,Z2199⟩,⟨(R u60 Z3004 60),Z6662,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z671,(R Z4246 u79 79),(R Z7737 u99 99),Z671⟩,⟨(R u93 Z1531 93),Z5192,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6090,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,(R Z6839 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u84 Z1025 84),Z4470,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5434,Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z7345,Z141⟩,⟨Z1304,(R Z4757 u72 72),Z1304,Z1304⟩,⟨Z2045,Z5645,Z2045,Z2045⟩,⟨(R u120 Z2817 120),Z6560,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,Z4132,Z7548,Z455⟩,⟨(R u60 Z1426 60),(R Z4892 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2240 u99 99),Z5980,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3049 u124 124),(R Z6706 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4331,(R Z7769 u99 99),(R u80 Z819 80)⟩,⟨(R u29 Z1569 29),(R Z5229 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6136 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1082 93),Z4511,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z5468,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6370,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z7082,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7088,(R u1 Z4 1)⟩,⟨(R u24 Z1099 24),Z4517,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1859,Z5479,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6382,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3825,(R Z7361 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R Z4766 u72 72),Z1323,Z1323⟩,⟨(R (R Z2055 u39 39) u56 56),Z5657,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2822 120),(R Z6570 u99 99),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z491,Z4144,Z7553,Z491⟩,⟨(R u84 Z1444 84),(R Z5058 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2250 60),(R Z5994 u99 99),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),Z6717,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4347,(R (R Z7775 u64 64) u99 99),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1592 93),(R Z5236 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,Z7145,(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z4556,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5526,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2664 84),Z6420,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z268,Z3880,Z7490,Z268⟩,⟨Z1355,(R Z4802 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5707,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2883 120),(R (R Z6600 u64 64) u99 99),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z554,(R Z4194 u79 79),(R Z7617 u64 64),Z554⟩,⟨(R u93 Z1487 93),Z5102,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R Z6026 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6750,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4397,Z7801,(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5262 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2480 80),Z6190,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3437,Z6922,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7226 u64 64),(R u65 Z63 65)⟩,⟨Z1190,Z4603,Z1190,Z1190⟩,⟨Z1956,Z5558,Z1956,Z1956⟩,⟨Z2752,(R Z6500 u99 99),Z2752,Z2752⟩⟩,⟨⟨Z305,(R Z3996 u72 72),Z7519,Z305⟩,⟨Z1388,(R Z4828 u72 72),Z1388,Z1388⟩,⟨(R u106 Z2180 106),Z5760,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z581 12),(R Z4215 u79 79),Z7710,(R u12 Z581 12)⟩,⟨(R u29 Z1504 29),Z5139,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),Z6802,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4436,(R Z7832 u64 64),(R u84 Z970 84)⟩,⟨Z1774,(R Z5306 u79 79),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6230 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z6992 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R Z7291 u64 64),(R u1 Z101 1)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z4704,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u103 Z2019 103),Z5611,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6538,Z2778,Z2778⟩⟩,⟨⟨(R u24 Z369 24),(R Z4032 u72 72),(R Z7537 u99 99),(R u24 Z369 24)⟩,⟨Z1410,(R Z4858 u72 72),Z1410,Z1410⟩,⟨Z2213,Z5868,Z2213,Z2213⟩,⟨Z3018,Z6678,Z3018,Z3018⟩⟩,⟨⟨Z696,(R Z4252 u79 79),Z7744,Z696⟩,⟨(R u93 Z1536 93),(R Z5212 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6100 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3304 120),(R Z6847 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4480,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1828,Z5445,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6288,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3566,Z7024,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7092,(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z4529,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1863,Z5498,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6390,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R (R Z7369 u64 64) u99 99),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z4771 u72 72) u79 79),Z1330,Z1330⟩,⟨(R u103 Z2061 103),Z5667,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),(R Z6576 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4152,Z7559,(R u106 Z503 106)⟩,⟨(R u29 Z1469 29),(R Z5068 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2260 12),Z6002,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3066 60),Z6723,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,(R Z7779 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5242 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6158,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7152,Z35⟩,⟨(R u24 Z1149 24),Z4571,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1927,Z5532,Z1927,Z1927⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6428,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z283,Z3885,Z7494,Z283⟩,⟨Z1359,(R Z4808 u72 72),Z1359,Z1359⟩,⟨(R u106 Z2165 106),Z5715,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6606,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4199 u79 79),Z7689,(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),Z5113,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),Z6757,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z926,Z4414,Z7808,Z926⟩,⟨(R Z1734 u42 42),(R Z5271 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2491 49),(R Z6198 u99 99),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,(R Z6950 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z7254,(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),Z4616,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨(R u120 Z2763 120),Z6514,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4003 u72 72),Z7523,(R Z325 u39 39)⟩,⟨Z1393,(R Z4836 u72 72),Z1393,Z1393⟩,⟨(R u106 Z2185 106),Z5781,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2982 106),Z6648,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4220 u79 79),Z7725,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1508 29),Z5152,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z6077,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3242,Z6829,Z3242,Z3242⟩⟩,⟨⟨Z981,Z4450,Z7844,Z981⟩,⟨Z1789,Z5421,Z1789,Z1789⟩,⟨Z2522,Z6244,Z2522,Z2522⟩,⟨Z3500,(R Z7002 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7312,(R u65 Z115 65)⟩,⟨Z1278,Z4730,Z1278,Z1278⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5619,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),(R Z4046 u72 72),Z7541,(R u1 Z415 1)⟩,⟨Z1414,(R Z4866 u72 72),Z1414,Z1414⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨Z3042,(R Z6688 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z715,Z4319,Z7748,Z715⟩,⟨(R u29 Z1556 29),(R Z5220 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6114,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3313 u124 124),(R Z6851 u99 99),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4494,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1832,Z5454,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3574,Z7045,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7106 u64 64),(R u65 Z22 65)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨(R Z1867 u99 99),Z5509,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2612 113),(R Z6398 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3868,(R Z7376 u64 64),Z244⟩,⟨Z1342,(R (R Z4775 u72 72) u79 79),Z1342,Z1342⟩,⟨(R u120 Z2068 120),Z5675,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2868 120),(R Z6584 u99 99),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4167,(R Z7588 u99 99),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),Z5089,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2270 106),Z6010,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6737,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4372,(R (R Z7786 u64 64) u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),(R Z5248 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2470 80),(R Z6168 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3384,(R Z6883 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7177,(R u1 Z39 1)⟩,⟨(R u24 Z1155 24),Z4584,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,Z5542,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,(R Z3980 u72 72),(R Z7500 u64 64),Z293⟩,⟨Z1370,(R Z4816 u72 72),Z1370,Z1370⟩,⟨(R u106 Z2172 106),Z5724,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2895 49),Z6614,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4204 u79 79),(R Z7697 u99 99),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z5121,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6050,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,Z6768,Z3195,Z3195⟩⟩,⟨⟨(R Z957 u20 20),Z4419,(R Z7816 u64 64),(R Z957 u20 20)⟩,⟨(R u106 Z1749 106),(R Z5279 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z6958 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7259 u99 99),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),Z4675,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z5588,Z1972,Z1972⟩,⟨Z2770,Z6522,Z2770,Z2770⟩⟩,⟨⟨Z354,(R Z4012 u72 72),Z7529,Z354⟩,⟨Z1400,(R Z4840 u72 72),Z1400,Z1400⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R Z2994 u124 124),Z6656,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4234 u79 79),(R Z7734 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5164,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6084,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,Z6833,Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1019 84),Z4466,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,Z5429,Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R Z6258 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,Z7010,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7319 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R Z4753 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R (R Z2810 u39 39) u56 56),Z6554,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4123 u79 79),(R Z7545 u64 64),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R Z4874 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2237 u99 99),Z5974,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3046 u124 124),Z6696,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4326,Z7761,(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5224 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6130,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R (R Z6855 u64 64) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),Z4507,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z5463,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7057,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7137 u99 99),(R u65 Z26 65)⟩,⟨Z1141,Z4550,Z1141,Z1141⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨Z2628,Z6412,Z2628,Z2628⟩⟩,⟨⟨Z261,Z3876,Z7390,Z261⟩,⟨Z1348,(R (R Z4783 u72 72) u79 79),Z1348,Z1348⟩,⟨(R Z2107 u42 42),Z5696,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u120 Z2874 120),(R Z6592 u99 99),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u12 Z520 12),Z4183,(R (R Z7604 u64 64) u99 99),(R u12 Z520 12)⟩,⟨(R u29 Z1483 29),Z5096,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6741,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z905 u20 20),Z4380,(R (R Z7796 u64 64) u99 99),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5256 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6179,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7187 u64 64),(R u1 Z43 1)⟩,⟨Z1161,Z4598,Z1161,Z1161⟩,⟨Z1949,Z5550,Z1949,Z1949⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),(R Z3990 u72 72),Z7515,(R Z297 u72 72)⟩,⟨Z1382,(R Z4824 u72 72),Z1382,Z1382⟩,⟨(R u106 Z2176 106),Z5752,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2933 113),(R Z6626 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4210 u79 79),Z7705,(R u12 Z574 12)⟩,⟨Z1500,Z5129,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6062,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z6773,Z3208,Z3208⟩⟩,⟨⟨Z962,Z4427,(R Z7822 u64 64),Z962⟩,⟨(R u106 Z1755 106),(R Z5298 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z6986,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7271 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1209 24),Z4691,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2006 103),Z5599,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2774 120),(R Z6531 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z360,(R Z4026 u72 72),(R Z7533 u99 99),Z360⟩,⟨Z1406,(R Z4848 u72 72),Z1406,Z1406⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨(R u60 Z3005 60),Z6668,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4247 u79 79),(R (R Z7740 u64 64) u99 99),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5208 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6092,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3294,Z6840,Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6274,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3547,Z7017,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3820,Z7346,(R u12 Z159 12)⟩,⟨Z1307,(R Z4758 u72 72),Z1307,Z1307⟩,⟨Z2048,Z5646,Z2048,Z2048⟩,⟨(R u120 Z2818 120),Z6562,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z459,Z4136,Z7549,Z459⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4893 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2241 u99 99),Z5986,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3050 u124 124),(R Z6708 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4332,(R Z7770 u99 99),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1580 93),(R Z5230 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6138,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,Z6860,Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1083 93),Z4512,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,Z5471,Z1855,Z1855⟩,⟨(R u49 Z2577 49),Z6372,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7089,(R u1 Z6 1)⟩,⟨Z1102,Z4518,Z1102,Z1102⟩,⟨Z1860,Z5480,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6384,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R Z7362 u99 99),(R u1 Z195 1)⟩,⟨Z1327,(R Z4767 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2057 103),Z5662,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6572 u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4146,Z7554,(R u106 Z492 106)⟩,⟨(R u84 Z1450 84),(R Z5061 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2251 12),(R Z5996 u99 99),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3060 60),Z6720,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4350,(R Z7776 u99 99),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5237 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),Z6150,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3351,(R Z6868 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,Z7146,(R u65 Z31 65)⟩,⟨Z1146,Z4566,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5527,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2666 120),Z6422,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z270,Z3881,Z7491,Z270⟩,⟨Z1356,(R Z4803 u72 72),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5708,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2887 120),Z6601,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z558,(R Z4195 u79 79),(R Z7622 u64 64),Z558⟩,⟨(R u93 Z1488 93),Z5105,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),(R Z6028 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6753,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),Z4402,(R Z7802 u64 64),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5266 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2481 80),Z6192,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3439,(R Z6923 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7240,(R u65 Z64 65)⟩,⟨Z1191,Z4604,Z1191,Z1191⟩,⟨Z1957,Z5572,Z1957,Z1957⟩,⟨Z2754,Z6504,Z2754,Z2754⟩⟩,⟨⟨Z308,(R Z3998 u72 72),Z7520,Z308⟩,⟨Z1389,(R Z4829 u72 72),Z1389,Z1389⟩,⟨(R u106 Z2182 106),Z5774,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2947 60),Z6638,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4216 u79 79),(R Z7711 u64 64),(R u12 Z585 12)⟩,⟨(R u29 Z1505 29),Z5147,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6072,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z6809 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4446,Z7835,(R u84 Z971 84)⟩,⟨(R Z1786 u39 39),(R Z5312 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),(R Z6232 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z6994,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z7307,(R u1 Z102 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4706,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u103 Z2023 103),Z5612,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2779,Z6540,Z2779,Z2779⟩⟩,⟨⟨(R u24 Z372 24),(R Z4042 u72 72),(R (R Z7538 u64 64) u99 99),(R u24 Z372 24)⟩,⟨Z1411,(R Z4859 u72 72),Z1411,Z1411⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨Z3037,Z6680,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z708 80),Z4314,Z7745,(R u80 Z708 80)⟩,⟨Z1553,(R Z5213 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6102,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3305 120),(R Z6848 u99 99),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4489,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1829,Z5448,Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6290 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3568,Z7029,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7093,(R u65 Z19 65)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨Z1864,Z5501,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6392,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7370,(R u65 Z232 65)⟩,⟨Z1333,(R (R Z4772 u72 72) u79 79),Z1333,Z1333⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5670,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u103 Z2832 103),(R Z6578 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4155,(R Z7565 u64 64),(R u106 Z504 106)⟩,⟨(R u29 Z1471 29),(R Z5071 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6004,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3067 60),Z6724,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4366,(R Z7780 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),(R Z5245 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6160,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3359,(R Z6877 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R Z7157 u64 64),(R u1 Z36 1)⟩,⟨(R u24 Z1151 24),Z4572,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1936,Z5536,Z1936,Z1936⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨Z290,Z3886,Z7495,Z290⟩,⟨Z1360,(R Z4811 u72 72),Z1360,Z1360⟩,⟨(R u106 Z2166 106),Z5716,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6608,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4200 u79 79),Z7692,(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),Z5114,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6038,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),Z6758,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,Z4415,Z7810,Z927⟩,⟨Z1735,(R Z5272 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R Z6200 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z6951,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R Z7256 u64 64),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),Z4618,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z5580,Z1968,Z1968⟩,⟨(R u120 Z2764 120),Z6516,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4006 u72 72),Z7525,(R u103 Z342 103)⟩,⟨Z1394,(R Z4837 u72 72),Z1394,Z1394⟩,⟨(R u106 Z2186 106),Z5782,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2989 106),(R Z6650 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4230 u79 79),(R Z7731 u64 64),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5155,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3258,(R Z6830 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z988,Z4451,Z7846,Z988⟩,⟨(R Z1791 u39 39),Z5422,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6252,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R Z7004 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7313,(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z4731,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2027 103),Z5620,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,Z6548,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),(R Z4047 u72 72),Z7542,(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),(R Z4867 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,Z5964,Z2225,Z2225⟩,⟨Z3043,Z6690,Z3043,Z3043⟩⟩,⟨⟨Z722,Z4320,Z7749,Z722⟩,⟨(R u29 Z1557 29),(R Z5221 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6118,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R Z6852 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4495,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1833,Z5455,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R Z7052 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7120,(R u65 Z23 65)⟩,⟨Z1131,Z4546,Z1131,Z1131⟩,⟨(R Z1868 u99 99),Z5510,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2614 113),(R Z6400 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3873,Z7381,Z247⟩,⟨Z1343,(R (R Z4778 u72 72) u79 79),Z1343,Z1343⟩,⟨(R u120 Z2070 120),Z5678,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2869 120),(R Z6586 u99 99),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4171,Z7589,(R u12 Z517 12)⟩,⟨(R u29 Z1476 29),Z5091,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,Z6012,Z2273,Z2273⟩,⟨(R (R u60 Z3075 60) u64 64),Z6738,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z883,Z4374,(R Z7789 u99 99),Z883⟩,⟨(R u80 Z1651 80),(R Z5249 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2471 80),Z6170,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R Z7179 u99 99),(R u1 Z40 1)⟩,⟨(R u24 Z1156 24),Z4586,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1945,Z5545,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3982 u72 72) u79 79),Z7512,(R Z294 u72 72)⟩,⟨Z1376,(R Z4817 u72 72),Z1376,Z1376⟩,⟨(R u106 Z2173 106),Z5741,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),Z6616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4206 u79 79),(R Z7698 u99 99),(R u12 Z568 12)⟩,⟨(R u93 Z1496 93),Z5126,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6052,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z6770 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R Z958 u20 20),Z4420,(R Z7817 u64 64),(R Z958 u20 20)⟩,⟨Z1751,(R Z5280 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7264 u64 64) u99 99),Z88⟩,⟨Z1200,Z4686,Z1200,Z1200⟩,⟨Z1974,Z5592,Z1974,Z1974⟩,⟨(R u120 Z2771 120),Z6524,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4014 u72 72),(R Z7530 u64 64),(R u24 Z356 24)⟩,⟨Z1402,(R Z4843 u72 72),Z1402,Z1402⟩,⟨Z2197,Z5806,Z2197,Z2197⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4235 u79 79),(R Z7735 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5181,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6086,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3263,Z6836,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1023 84),Z4467,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨(R u49 Z2527 49),(R Z6260 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,Z7011,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7343,(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z4754 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨(R (R Z2812 u39 39) u56 56),Z6556,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4124 u79 79),Z7546,(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4875 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨(R Z3047 u124 124),(R Z6700 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4327,(R Z7762 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5225 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6132,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1076 93),Z4508,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5464,Z1837,Z1837⟩,⟨Z2574,(R Z6366 u99 99),Z2574,Z2574⟩,⟨Z3593,Z7060,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7138 u99 99),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z4551,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5519,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6414 u99 99),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z262,Z3877,(R Z7394 u64 64),Z262⟩,⟨Z1349,(R Z4799 u72 72),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5697,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u120 Z2877 120),(R Z6594 u99 99),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4184,Z7607,(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),Z5097,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6020,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6742,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z906 u20 20),Z4384,Z7797,(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2477 80),Z6180,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3432,(R Z6900 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R Z7206 u99 99),(R u1 Z44 1)⟩,⟨Z1164,Z4599,Z1164,Z1164⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨Z2742,Z6494,Z2742,Z2742⟩⟩,⟨⟨Z298,(R Z3991 u72 72),Z7516,Z298⟩,⟨Z1383,(R Z4825 u72 72),Z1383,Z1383⟩,⟨(R u106 Z2177 106),Z5755,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2934 113),(R Z6628 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4211 u79 79),Z7706,(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),Z5132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z6778 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z967 84),Z4430,Z7825,(R u84 Z967 84)⟩,⟨(R u106 Z1756 106),(R Z5301 u79 79),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,Z6987,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7277 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1215 24),Z4692,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2007 103),Z5602,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2775 120),(R Z6532 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4027 u72 72),(R Z7534 u99 99),(R u24 Z363 24)⟩,⟨Z1407,(R Z4849 u72 72),Z1407,Z1407⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u60 Z3006 60),(R Z6672 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4248 u79 79),Z7741,(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5209 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6094,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u120 Z3298 120),Z6841,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u84 Z1030 84),Z4476,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6278,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,Z7019,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,Z7351,(R Z164 u20 20)⟩,⟨Z1316,(R Z4759 u72 72),Z1316,Z1316⟩,⟨(R Z2052 u39 39),Z5652,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6564,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4138,Z7550,(R u12 Z460 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z4896 u72 72),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨Z3051,(R Z6712 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4334,(R Z7771 u99 99),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1581 93),(R Z5233 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6142,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩,⟨⟨Z1091,Z4514,Z1091,Z1091⟩,⟨Z1856,Z5472,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6374,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,Z7085,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7090,(R u1 Z7 1)⟩,⟨(R u24 Z1107 24),Z4519,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7364 u99 99),(R u65 Z221 65)⟩,⟨Z1328,(R (R Z4769 u72 72) u79 79),Z1328,Z1328⟩,⟨(R u103 Z2058 103),Z5663,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2827 103),(R Z6574 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z495 106),Z4147,Z7555,(R u106 Z495 106)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5063 u79 79),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5998,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3061 60),Z6721,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,(R Z7777 u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u79 79),(R Z5238 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2457 u16 16),Z6154,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z7148,(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z4567,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5530,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6424,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z281,Z3882,(R Z7492 u99 99),Z281⟩,⟨Z1357,(R Z4804 u72 72),Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z5711,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6602,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4196 u79 79),Z7625,(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),Z5109,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6030,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,(R Z6755 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z923 84),Z4403,Z7805,(R u84 Z923 84)⟩,⟨Z1712,(R Z5267 u79 79),Z1712,Z1712⟩,⟨Z2482,Z6194,Z2482,Z2482⟩,⟨Z3451,Z6924,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z7241,(R u65 Z65 65)⟩,⟨Z1192,Z4614,Z1192,Z1192⟩,⟨Z1962,Z5575,Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z6508,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z321,(R Z4000 u72 72),(R Z7521 u64 64),Z321⟩,⟨Z1391,(R Z4832 u72 72),Z1391,Z1391⟩,⟨(R u106 Z2183 106),Z5777,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2959 60),Z6640,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4218 u79 79),Z7716,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1506 29),Z5148,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6074,Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z6811,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z979,Z4447,(R Z7841 u64 64),Z979⟩,⟨(R Z1787 u39 39),Z5418,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2520 113),Z6238,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3496,(R Z7000 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z7309,(R u1 Z103 1)⟩,⟨Z1254,Z4707,Z1254,Z1254⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5615,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2780,Z6542,Z2780,Z2780⟩⟩,⟨⟨(R Z375 u16 16),(R Z4043 u72 72),Z7539,(R Z375 u16 16)⟩,⟨Z1412,(R Z4862 u72 72),Z1412,Z1412⟩,⟨Z2219,Z5956,Z2219,Z2219⟩,⟨Z3038,Z6682,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z711 80),Z4316,Z7746,(R u80 Z711 80)⟩,⟨(R u29 Z1554 29),(R Z5216 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6104,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3306,(R Z6849 u99 99),Z3306,Z3306⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4490,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1830,Z5449,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6292 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3569,(R Z7030 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7094 u64 64),(R u65 Z20 65)⟩,⟨Z1120,Z4531,Z1120,Z1120⟩,⟨(R Z1865 u99 99),Z5502,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2603 113),Z6394,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7371,(R u65 Z233 65)⟩,⟨Z1335,(R (R Z4773 u72 72) u79 79),Z1335,Z1335⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5671,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u103 Z2833 103),(R Z6580 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4156,Z7586,(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5072 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6006,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3068 60),Z6728,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4368,(R (R Z7781 u64 64) u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),(R Z5246 u79 79),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6164,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3375,Z6878,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7162 u64 64),(R u1 Z37 1)⟩,⟨(R u24 Z1153 24),Z4582,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,(R Z3978 u72 72),Z7498,Z291⟩,⟨Z1368,(R Z4812 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2170 106),Z5719,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6610,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4202 u79 79),Z7695,(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),Z5116,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),(R Z6763 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,Z4416,(R Z7811 u64 64),Z934⟩,⟨(R Z1736 u42 42),(R Z5275 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2506 113),Z6202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z6952,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7257 u99 99),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),Z4619,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z345 103),(R Z4007 u72 72),Z7527,(R u103 Z345 103)⟩,⟨Z1395,(R Z4838 u72 72),Z1395,Z1395⟩,⟨(R u106 Z2187 106),Z5788,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2991 106),(R Z6652 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4231 u79 79),(R Z7732 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5156,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,Z6831,Z3259,Z3259⟩⟩,⟨⟨(R u84 Z1017 84),Z4452,(R Z7848 u64 64),(R u84 Z1017 84)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6254,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R (R Z7008 u64 64) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7314,(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),Z4732,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5623,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2805,Z6550,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),(R Z4048 u72 72),Z7543,(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R Z4870 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2234,Z5966,Z2234,Z2234⟩,⟨Z3044,Z6692,Z3044,Z3044⟩⟩,⟨⟨(R Z745 u16 16),Z4322,(R Z7753 u64 64),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5222 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6120,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R Z6853 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z1042,Z4496,Z1042,Z1042⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6360,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7054,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7126,(R u65 Z24 65)⟩,⟨Z1139,Z4547,Z1139,Z1139⟩,⟨(R Z1869 u99 99),Z5511,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2616 113),Z6408,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z3874,(R Z7382 u64 64),Z256⟩,⟨Z1346,(R (R Z4779 u72 72) u79 79),Z1346,Z1346⟩,⟨(R u120 Z2073 120),Z5679,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2871 120),(R Z6588 u99 99),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4172,(R Z7596 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1477 29),Z5092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2279 106),Z6014,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6739 u99 99),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z901,Z4378,(R (R Z7790 u64 64) u99 99),Z901⟩,⟨(R Z1654 u88 88),(R Z5252 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2472,Z6172,Z2472,Z2472⟩,⟨Z3392,Z6887,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z7180,(R u1 Z41 1)⟩,⟨(R u24 Z1158 24),Z4587,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1946,Z5546,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3983 u72 72) u79 79),(R Z7513 u99 99),(R Z295 u72 72)⟩,⟨Z1380,(R Z4820 u72 72),Z1380,Z1380⟩,⟨(R u106 Z2174 106),Z5742,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2927 113),Z6618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4207 u79 79),(R Z7703 u99 99),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z5127,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6058,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,Z6771,Z3206,Z3206⟩⟩,⟨⟨(R Z959 u20 20),Z4422,Z7818,(R Z959 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5283 u79 79),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,Z6984,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z7265,(R u1 Z89 1)⟩,⟨(R u24 Z1203 24),Z4687,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,Z5593,Z1975,Z1975⟩,⟨(R u120 Z2772 120),Z6528,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z357,(R Z4015 u72 72),(R Z7531 u99 99),Z357⟩,⟨Z1403,(R Z4844 u72 72),Z1403,Z1403⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R u60 Z3000 60),Z6660,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4236 u79 79),(R Z7736 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5182,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3292 120),(R Z6838 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u84 Z1024 84),Z4468,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6266,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3545,(R Z7015 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3816,(R Z7344 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1299 93),(R Z4755 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,Z5642,Z2043,Z2043⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6558,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4130,Z7547,(R u65 Z452 65)⟩,⟨(R u12 Z1425 12),(R Z4889 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2239 u99 99),Z5978,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3048 u124 124),Z6704,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z750,Z4328,(R Z7765 u64 64),Z750⟩,⟨(R u29 Z1568 29),(R Z5226 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z6134 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z6857,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1077 93),Z4510,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5467,Z1838,Z1838⟩,⟨Z2575,(R Z6368 u99 99),Z2575,Z2575⟩,⟨Z3595,(R Z7067 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7139 u99 99),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),Z4552,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2660 120),(R Z6416 u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z263,Z3878,(R Z7396 u64 64),Z263⟩,⟨Z1353,(R Z4800 u72 72),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5700,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u120 Z2878 120),(R Z6596 u99 99),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z524,Z4187,Z7608,Z524⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z6022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6747 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4386,Z7798,(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5258 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6182,Z2478,Z2478⟩,⟨Z3433,Z6909,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7207,(R u1 Z45 1)⟩,⟨Z1186,Z4600,Z1186,Z1186⟩,⟨Z1953,Z5554,Z1953,Z1953⟩,⟨Z2743,Z6496,Z2743,Z2743⟩⟩,⟨⟨(R Z299 u72 72),(R Z3992 u72 72),Z7517,(R Z299 u72 72)⟩,⟨Z1384,(R Z4826 u72 72),Z1384,Z1384⟩,⟨(R u106 Z2178 106),Z5756,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2939 113),Z6630,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4212 u79 79),Z7707,(R u12 Z579 12)⟩,⟨(R u29 Z1502 29),Z5137,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z6066 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z6797 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z968 84),Z4432,(R Z7826 u64 64),(R u84 Z968 84)⟩,⟨Z1761,(R Z5302 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6226,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R Z7282 u64 64),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4702,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u103 Z2012 103),Z5607,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2776 120),(R Z6534 u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4030 u72 72),(R Z7535 u99 99),(R u24 Z365 24)⟩,⟨Z1408,(R Z4850 u72 72),Z1408,Z1408⟩,⟨Z2211,Z5856,Z2211,Z2211⟩,⟨(R u60 Z3008 60),Z6674,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4250 u79 79),Z7742,(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5210 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6096,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u120 Z3299 120),Z6842,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u84 Z1031 84),Z4477,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,Z5442,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6280,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3563,Z7020,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3823,(R Z7352 u64 64),(R u84 Z177 84)⟩,⟨Z1321,(R Z4762 u72 72),Z1321,Z1321⟩,⟨(R (R Z2053 u39 39) u56 56),Z5653,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2820 120),(R Z6566 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4140,(R Z7551 u64 64),(R u12 Z471 12)⟩,⟨Z1440,(R Z4897 u72 72),Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z5990,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3054 60),Z6713,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4336,(R Z7773 u99 99),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),(R Z5234 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z6144,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,(R Z6862 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1095,Z4515,Z1095,Z1095⟩,⟨Z1857,Z5475,Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R Z7086 u99 99),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39206 ok39206)
