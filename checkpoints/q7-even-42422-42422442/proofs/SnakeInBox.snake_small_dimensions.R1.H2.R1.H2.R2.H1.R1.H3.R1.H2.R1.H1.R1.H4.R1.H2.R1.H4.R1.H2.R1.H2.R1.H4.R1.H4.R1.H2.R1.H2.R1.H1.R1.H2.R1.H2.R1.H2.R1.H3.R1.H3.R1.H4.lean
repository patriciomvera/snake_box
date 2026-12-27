import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s28959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 101165338640520) (lf 7822239221555506102288) (lf 101165338640520) (lf 101165338640520)) (node (lf 12684992669) (lf 8265096207105371308084) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7305658333200028598407) (lf 774704902311346204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 7896017195049270280216) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 891797947766325260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458493610)) (node (node (lf 7527046286980976582794) (lf 963864889196724268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362461229) (lf 7822284264148849655836) (lf 4362461229) (lf 4362461229)) (node (lf 12322848423038629232654) (lf 828752501791981604) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 17248919773)) (node (node (lf 86321931657349) (lf 1008922871206674499) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 7896017206044386557996) (lf 100617327796375) (lf 100617327796375)) (node (lf 696393) (lf 108860778528776) (lf 696393) (lf 696393)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 963849490866487312) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 8265042170506912530496) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 135253084520516) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 918820090991370268) (lf 110510650499205) (lf 110510650499205)) (node (lf 127554490237064) (lf 7822338305145354944536) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107132035271) (lf 891797947900542990) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877742)) (node (node (lf 96216999387271) (lf 1008901980485607470) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1107976778201088038) (lf 14295916691) (lf 14295916691)) (lf 16577847487)) (node (node (lf 1237015) (lf 8264825971336519286800) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7822338316140471222316) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 90169349013516) (lf 1810643) (lf 1810643)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 900827137522073616) (lf 9463472261) (lf 9463472261)) (node (lf 999886538786652302) (lf 8264843990133075312664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1008923970718318670) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 17181868148) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 878296495940796446) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 7822131141761518780444) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 1062934734143586324) (lf 13758980235) (lf 13758980235)) (lf 16443662549)) (node (node (lf 114908697059469) (lf 1008913531129298998) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025331) (lf 7822230222052832739358) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 1107993270875504708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935)) (node (node (lf 118207768879239) (lf 7084261372214724771856) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 7527091332868290822190) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 13959806990) (lf 6241755165) (lf 6241755165)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 864780748853870616) (lf 1543626759) (lf 1543626759)) (node (lf 15369347237) (lf 774702704026288152) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 114359612276744) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959)) (node (node (lf 95118293049483) (lf 1008895937332641822) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154436111) (lf 7527055294175667142684) (lf 3154436111) (lf 3154436111)) (node (lf 121510062301381) (lf 13154607172) (lf 121510062301381) (lf 121510062301381)) (lf 7986913385)) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 954849988058923038) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1108013062084804712) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195157)) (node (node (lf 31337759301653) (lf 6641611572038928285712) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 7896161322331974303790) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 91269531746326) (lf 15101321431) (lf 15101321431)) (lf 3539277)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 253979) (lf 7527136352371890192400) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 864791189248278582) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 134151559610406) (lf 1876163) (lf 1876163))) (node (node (lf 9740205138888510980100) (lf 810737553593761820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 7896026202248525037592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1071941932861472780) (lf 57729259987013) (lf 57729259987013)) (lf 15906726093)) (node (node (lf 25840603766799) (lf 819750800632234030) (lf 25840603766799) (lf 25840603766799)) (node (lf 532527) (lf 7896125283639350624284) (lf 532527) (lf 532527)) (node (lf 114912724066449) (lf 1062939682415673380) (lf 114912724066449) (lf 114912724066449)) (lf 140753864851676)) (node (node (lf 117108257235077) (lf 5756068777307456864272) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 7896026213243641315372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 598041) (lf 17180983304) (lf 598041) (lf 598041)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 8265105194513416765456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 135253218738246) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 107212853329948) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 963853888912998424) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1062934733740933134) (lf 114912455598217) (lf 114912455598217)) (lf 893033)) (node (node (lf 6420178585566483398790) (lf 864790088998453300) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 114361558589496) (lf 46734814781461) (lf 46734814781461)) (lf 140753462083774)) (node (node (lf 30238650327059) (lf 6641530507245635469328) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 1008900880974069804) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 108861046964236) (lf 1827019) (lf 1827019)) (lf 3473719))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 6715326495137909162008) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 13959913595) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 936857587298123844) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582149) (lf 878301993499017246) (lf 24740152582149) (lf 24740152582149)) (node (lf 90673421238057828838834188) (lf 6641602571436743295004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 10067337238) (lf 42336231399437) (lf 42336231399437)) (lf 16443416757)) (node (node (lf 936828446616682632) (lf 107215269249088) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 819741998834958366) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839052823) (lf 1062958374113345606) (lf 5839052823) (lf 5839052823)) (lf 3178761)) (node (node (lf 100615985488007) (lf 7822131135164449013776) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7379562416274619760686) (lf 516147) (lf 516147)) (node (lf 1810645) (lf 135249460641806) (lf 1810645) (lf 1810645)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 83568118751256) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 6641611576436974796824) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1098963530357309448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 860263)) (node (node (lf 95117487743109) (lf 878297596391964716) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 6715425576528734748700) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1704091) (lf 130306960629957) (lf 130306960629957)) (lf 7986815033)) (node (node (lf 46731190542357) (lf 954875284275494988) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 8265105202209998159902) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1108015261108060268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 3825410071) (lf 783705505234534416) (lf 3825410071) (lf 3825410071)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 134150485868566) (lf 14967038111) (lf 14967038111)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 8265006115321614434320) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 8265060179407863906358) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 13960151096) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 819740898585133084) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880999) (lf 864774696573861912) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 698139315632504846) (lf 57729259986953) (lf 57729259986953)) (lf 15906676909)) (node (node (lf 43433863536651) (lf 900827139535339566) (lf 43433863536651) (lf 43433863536651)) (node (lf 368657) (lf 8265096193911231774748) (lf 368657) (lf 368657)) (node (lf 114912656949392) (lf 140748495478820) (lf 114912656949392) (lf 114912656949392)) (lf 134156258083004)) (node (node (lf 117110136348821) (lf 6641512492847125954576) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 8560172030501967134728) (lf 761883) (lf 761883)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 2483101701) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 6641530511643681980440) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 7896161332227578953792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 15973613678) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 963859940924637212) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 8265105198911463276568) (lf 15772000427) (lf 15772000427)) (node (lf 936859236700815496) (lf 140747891392526) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 1008905279020490804) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864357) (lf 783713201815928862) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 1107986673805738040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248821441)) (node (node (lf 84023517546404981246148614) (lf 702640711941718032) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 6715425586424339398702) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 17181016076) (lf 1663131) (lf 1663131)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 711652308504789016) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 7822131139562495524888) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 698136016694919176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1044949475913433156) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932933) (lf 918841536971112478) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 774704903049543708) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 1044920335768289302) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7986667575)) (node (node (lf 114358941221000) (lf 963875884313002048) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 7527136360068471586846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 140750777180230) (lf 65426780905495) (lf 65426780905495)) (lf 3457291)) (node (node (lf 6715326495144419672198) (lf 6641602564839673528336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 1071971070053826574) (lf 1810589) (lf 1810589)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 963853888912908312) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 7527055291976643887128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 698139315498287116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108541542600)) (node (node (lf 112711552868493) (lf 864785697394393132) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458746023) (lf 7896017197248293535772) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 15973179502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958521)) (node (node (lf 46732801187861) (lf 116553870327875) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 7379481350381815316524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 140753461534830) (lf 794711) (lf 794711)) (lf 3359007)) (node (node (lf 3825410057) (lf 7084360451406527102992) (lf 3825410057) (lf 3825410057)) (node (lf 4094009373) (lf 7379562419573154644020) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 91270471270436) (lf 141302345490641) (lf 141302345490641)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 918813494055895056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 7527172407557188288576) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 135252279214136) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 878307490923020316) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637717129) (lf 900803493592891416) (lf 15637717129) (lf 15637717129)) (node (lf 7047028745) (lf 738675560569667598) (lf 7047028745) (lf 7047028745)) (lf 1957999)) (node (node (lf 81605370723237347941498886) (lf 107214061289518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 6715389548831227346974) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1044926383417786406) (lf 5839167571) (lf 5839167571)) (lf 17248936159)) (node (node (lf 7822230220957885309074) (lf 7526956208386795044880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 7527172396562072010796) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 1071971069651173384) (lf 680011) (lf 680011)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 7526974227183351070744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8265105225299742343240) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 135255768875116) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 1008892084880957468) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 828747553519894548) (lf 1663051) (lf 1663051)) (lf 16309182643)) (node (node (lf 1140973581) (lf 878307492667850806) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 6715425577628246376478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 1044942876092203076) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3219847)) (node (node (lf 87421443301511) (lf 6346391609265000529936) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 7822230230848925761582) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 90169483231246) (lf 6510321741) (lf 6510321741)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 810737553325326360) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 6641602569237720039448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 747682759421771784) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1071984268622545000) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 954849988058832926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674252) (lf 6641611578635998052380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082829) (lf 11007123492) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975)) (node (node (lf 12013707411) (lf 1008911876090257472) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 17181573275) (lf 135804116164759) (lf 135804116164759)) (lf 3293453)) (node (node (lf 7896026205551489900678) (lf 774698305979777040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 7896125293534955274286) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 129752305074196) (lf 6510338079) (lf 6510338079)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 12282355879) (lf 8264925054926368129048) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 738675560435449868) (lf 118210990497927) (lf 118210990497927)) (lf 15906726059)) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 8264961085922410414108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 16509788278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007723)) (node (node (lf 117108257235091) (lf 123151745400899) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 7084360466799689891884) (lf 135802102669491) (lf 135802102669491)) (node (lf 712729) (lf 76974940848136) (lf 712729) (lf 712729)) (lf 3522847)) (node (node (lf 828746454143238280) (lf 7896017190651223769104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 7896071253637961613364) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 129753378816036) (lf 140752589668560) (lf 140752589668560)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 101165338624136) (lf 7896026197850478526480) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548461) (lf 8265105214304626065460) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 108862791794726) (lf 1892581) (lf 1892581))) (node (node (lf 1122313) (lf 878296495806578716) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 8264952076524132401176) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 114359612309516) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613)) (node (node (lf 7527046286980775231620) (lf 1008900885470511148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154485265) (lf 7896071240443822080028) (lf 3154485265) (lf 3154485265)) (node (lf 12322920480632667160590) (lf 882795697320525860) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17248919741)) (node (node (lf 99516339658901) (lf 1008922877850550356) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 8264952087519248678956) (lf 135801968418967) (lf 135801968418967)) (node (lf 696345) (lf 129751499767816) (lf 696345) (lf 696345)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 121506572181645) (lf 1008885487811280912) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 918839882334961728) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 17181474884) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 918841536836894748) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279761125512) (lf 7896125281440327368728) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 114359612325902) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937)) (node (node (lf 96217938927759) (lf 1008913530592428078) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 140748629696550) (lf 16309215443) (lf 16309215443)) (lf 140753999085790)) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 8265060173910305767468) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 91268860657676) (lf 1810635) (lf 1810635)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 954842291477438480) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 6346391613663047041048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 17181884534) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 783715955963707422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 7895918118056491204636) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 1071941933398343700) (lf 15772246155) (lf 15772246155)) (lf 16443662517)) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 140750642962500) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3449251)) (node (node (lf 118209782161559) (lf 7379409277394614468624) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 7822239238048180518958) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 129751902421006) (lf 1843421) (lf 1843421)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 864774695835664408) (lf 2617368583) (lf 2617368583)) (node (lf 12148056197) (lf 7822194189957278826520) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 1044920334828765192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927)) (node (node (lf 112710479093899) (lf 1008893184392585246) (lf 112710479093899) (lf 112710479093899)) (node (lf 7449468967) (lf 7822203199355556839452) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 13154345028) (lf 130306155323589) (lf 130306155323589)) (lf 974965)) (node (node (lf 1220629) (lf 1008916274136809539) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 963857187447881758) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 140753058881640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211543)) (node (node (lf 1677910037) (lf 7084333429808762830864) (lf 1677910037) (lf 1677910037)) (node (lf 855787295240175770) (lf 8265096203806836424750) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 101165136543766) (lf 1843423) (lf 1843423)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221203) (lf 864770298527350800) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 7822284278442500816950) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 135251071254566) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143286557491204) (lf 810733699330375708) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 8264961083723387158552) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1098963530625744908) (lf 40136939708425) (lf 40136939708425)) (lf 15906726061)) (node (node (lf 43432789811215) (lf 864786796906020910) (lf 43432789811215) (lf 43432789811215)) (node (lf 385041) (lf 8265060165114212745244) (lf 385041) (lf 385041)) (node (lf 123709085556881) (lf 1071946881670430756) (lf 123709085556881) (lf 123709085556881)) (lf 140753864851644)) (node (node (lf 117110136316053) (lf 5829855753602429288464) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (lf 3260711))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 5829873772398985314328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 954868679756595264) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 17181491270) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 954852741669879836) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 1008889885857792024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 1071941932995690510) (lf 128106595131529) (lf 128106595131529)) (lf 202317522370664)) (node (node (lf 711647915559436422) (lf 878307492533633076) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 1062950677531951160) (lf 7852433477) (lf 7852433477)) (lf 135255903944894)) (node (node (lf 47832446984211) (lf 6715317483540607893520) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 7896161321232462676012) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 13959790604) (lf 1826971) (lf 1826971)) (lf 3506487))) (node (node (node (lf 11074117765) (lf 734172511369134104) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 129752774959212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 8560181070686570725444) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 864780749256523806) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 6715389547731715719196) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 747682760361295894) (lf 59928551661581) (lf 59928551661581)) (lf 134705544077493)) (node (node (lf 936828446616682632) (lf 954868685058244672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 7822239229252087496734) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667543) (lf 1071965573368102982) (lf 7986667543) (lf 7986667543)) (lf 3211529)) (node (node (lf 118208171532423) (lf 7895918111459421437968) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 7527136368864564609070) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 17181032462) (lf 14832803997) (lf 14832803997)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 107212584894488) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 6715398552731947221016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (lf 860233)) (node (node (lf 112709673787525) (lf 810742501865848876) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943849737030778894) (lf 7084360458003596869660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 15570526312) (lf 121509793800333) (lf 121509793800333)) (lf 974905)) (node (node (lf 46732801155093) (lf 1008918477656555596) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 140753327317100) (lf 6510272597) (lf 6510272597)) (lf 3440925)) (node (node (lf 31337759285257) (lf 7895990169053459496976) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 7527091336166825705524) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 135249997512726) (lf 1826975) (lf 1826975)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1269899) (lf 7822320286348798918672) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 1008906378532208694) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 878301993364799516) (lf 9731907719) (lf 9731907719)) (node (lf 15637733513) (lf 7822284261949826400280) (lf 15637733513) (lf 15637733513)) (node (lf 7047028805) (lf 698140415144149006) (lf 7047028805) (lf 7047028805)) (lf 130307497500845)) (node (node (lf 43432789794823) (lf 918829992434565166) (lf 43432789794823) (lf 43432789794823)) (node (lf 532497) (lf 8265105201110486532124) (lf 532497) (lf 532497)) (node (lf 123159329734800) (lf 882796796832153638) (lf 123159329734800) (lf 123159329734800)) (lf 17249001711)) (node (node (lf 117110136283269) (lf 6715299469142098378768) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (lf 3522861))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 6715317487938654404632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 8265096213702441074752) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 16510484598) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 963856087936163868) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 6346391615862070296604) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 10403086356) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 1008913530995081268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 7822203200455068467230) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 140749837656120) (lf 117112149942421) (lf 117112149942421)) (lf 3162371)) (node (node (lf 87421443301523) (lf 7822122127965194256400) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 7084360467899201519662) (lf 12416639129) (lf 12416639129)) (node (lf 999920077649821850) (lf 936849886958518284) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 774702701744513048) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 7895918115857467949080) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 698139315229851656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1153049061109858372) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217674757) (lf 89620801503262) (lf 42334217674757) (lf 42334217674757)) (node (lf 846771849111306380) (lf 7822194192156302082076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 1071941933532561430) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798700558169410289718)) (node (node (lf 1543675923) (lf 963875879145463872) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 127557308735592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 7084324422609508073488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1098992667818098702) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 783709903281045528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217785703672605851654) (lf 698140415009931276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925227)) (node (node (lf 95118293049477) (lf 878307491996762156) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 16375832692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 860217)) (node (node (lf 83418980840614172431630340) (lf 117653516173379) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 7822203208151649861676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510272537) (lf 1108019659154571380) (lf 6510272537) (lf 6510272537)) (lf 3408159)) (node (node (lf 84122774184073) (lf 7527082309176361648144) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 101166076067876) (lf 141302345474257) (lf 141302345474257)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038606868) (lf 7896125277042280857616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 900825483825446976) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 17181376568) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 900809546141335580) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 7822320290746845429784) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 747682759824424974) (lf 114912455614661) (lf 114912455614661)) (lf 7449731119)) (node (node (lf 87420906365067) (lf 963865983540813870) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717969971) (lf 7084324430306089467934) (lf 7717969971) (lf 7717969971)) (node (lf 5704933395) (lf 1062940781927301158) (lf 5704933395) (lf 5704933395)) (lf 17248936127)) (node (node (lf 7822230218758660702340) (lf 684626313432203280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 9076897037348888281096) (lf 1007691) (lf 1007691)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 105014031999119) (lf 702645109988229144) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 1008918473160114252) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 135255903092846) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 1008913529384468508) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 7084261378811794538524) (lf 3020251173) (lf 3020251173)) (node (lf 5302231115) (lf 882790749048438804) (lf 5302231115) (lf 5302231115)) (lf 1108019665060905138)) (node (node (lf 1140973577) (lf 900827140072210486) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7084360459103108497438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 1062957274601717828) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227907)) (node (node (lf 100615985504407) (lf 6420178585559972954128) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526425) (lf 7896017207143898185774) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 91268994875406) (lf 6510321693) (lf 6510321693)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 810731500307120152) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 6715389545532692463640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 828747552714588168) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1071986467645800556) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720907) (lf 954870333990141982) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 11141341222) (lf 130305886871749) (lf 130305886871749)) (lf 16577781943)) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 900806792127774750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1062977065811017832) (lf 135804653068487) (lf 135804653068487)) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 7822194185559232315408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 8265060175009817395246) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 134150351650836) (lf 6376054863) (lf 6376054863)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 734173611149213724) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 6715425574329711493144) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 747682759690207244) (lf 127008023044231) (lf 127008023044231)) (lf 16040943819)) (node (node (lf 6346382602072256233604) (lf 918841537910636588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 7379562406379015110684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61029271330887) (lf 2097307) (lf 61029271330887) (lf 61029271330887)) (lf 17248985325)) (node (node (lf 99516339626131) (lf 123158389325902) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 7527082324569524437036) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510256201) (lf 936826796945555464) (lf 6510256201) (lf 6510256201)) (lf 3178789)) (node (node (lf 84122707067016) (lf 8264952072126085890064) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 134151425392676) (lf 140752589652176) (lf 140752589652176)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 7379562420672666271798) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 13960003622) (lf 1925349) (lf 1925349))) (node (node (lf 9739988966106397196292) (lf 783715955829489692) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 1044920335097200652) (lf 1646665) (lf 1646665)) (lf 7315693645)) (node (node (lf 7527046286980976582788) (lf 1008900880973979692) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 385069) (lf 8265006121918684200988) (lf 385069) (lf 385069)) (node (lf 12322920488879339945998) (lf 891802896575283236) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17248788669)) (node (node (lf 117108525703317) (lf 1008923970718318659) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794697) (lf 134149546344456) (lf 794697) (lf 794697)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 846763051944411276) (lf 7896161305839299887120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564847) (lf 7822338327135587500096) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 13960265798) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 89620667285532) (lf 110511187370117) (lf 110511187370117)) (node (lf 127555698213000) (lf 8265060162915189489688) (lf 127555698213000) (lf 127555698213000)) (node (lf 128106595147913) (lf 114358739755022) (lf 128106595147913) (lf 128106595147913)) (lf 909421)) (node (node (lf 96217938911371) (lf 819754091852234787) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 882806692436803640) (lf 14430134419) (lf 14430134419)) (lf 140753999085758)) (node (node (lf 47830836387863) (lf 6346382602065745772560) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 954857684640317484) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 101164465455116) (lf 1810587) (lf 1810587)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 954870333050617872) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 6420178589958019465240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 85221278965768) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 936857586492817464) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 8264852999531353325596) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 1107970730417373204) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443547861)) (node (node (lf 114908697043081) (lf 918839888039215168) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 7379517371482252951582) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 114362498113606) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 7896026214343152943150) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 130851414065166) (lf 15101304989) (lf 15101304989)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 900803493190197272) (lf 4764852231) (lf 4764852231)) (node (lf 15369412773) (lf 7895981166252251250712) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 1062934733338279944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959)) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449468943) (lf 7895990175650529263644) (lf 7449468943) (lf 7449468943)) (node (lf 114912724033677) (lf 13288824902) (lf 114912724033677) (lf 114912724033677)) (lf 7986913337)) (node (node (lf 29139004465171) (lf 1008916280780783688) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 1008893184392675358) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 1071986464089030764) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326231)) (node (node (lf 31337759301641) (lf 7379481334988652527632) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 129752439291926) (lf 15101321375) (lf 15101321375)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 1286299) (lf 7822284257551779889168) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 7896071254737473241142) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 17181229094) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277830) (lf 878300893853155356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 7379562404179991855128) (lf 11208532105) (lf 11208532105)) (node (lf 7047028807) (lf 1107970729880502284) (lf 7047028807) (lf 7047028807)) (lf 130307900154029)) (node (node (lf 43433863553039) (lf 864786790463569966) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362444817) (lf 963856087936253980) (lf 4362444817) (lf 4362444817)) (node (lf 123709085524113) (lf 1098968479434702884) (lf 123709085524113) (lf 123709085524113)) (lf 140753864720572)) (node (node (lf 99516339626117) (lf 6346364587667236257808) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 7305793433487435923464) (lf 761931) (lf 761931)) (lf 3309863))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 6346382606463792283672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 963875879145553984) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 15570960488) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490069641) (lf 954848888547205148) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 7896161310237346398232) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 1098963530759962638) (lf 128107132035209) (lf 128107132035209)) (lf 1990771)) (node (node (lf 783705509597364358) (lf 900827139937992756) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 7084333437505344225310) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704818709) (lf 1071957876786708536) (lf 5704818709) (lf 5704818709)) (lf 2105569)) (node (node (lf 30238650327047) (lf 7084252365015470014480) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107974297) (lf 8265096202707324796972) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 134149814779916) (lf 1728715) (lf 1728715)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 702645109250031640) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 7526983234382605828120) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 130852286586990) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 9002902928456405270596) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 864777994370547742) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 891797948437413910) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1103514964915290292)) (node (node (lf 114358941237388) (lf 954868679756505152) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859460757) (lf 8264961087021922041886) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 1098987171132375110) (lf 47834326425623) (lf 47834326425623)) (lf 3293449)) (node (node (lf 118209782210711) (lf 8264852992934283558928) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 864786791201767470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810637) (lf 936839991487938574) (lf 1810637) (lf 1810637)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 954846689523949592) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 7084333434206809341976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 140747891343368) (lf 47834058006599) (lf 47834058006599)) (lf 15638257865)) (node (node (lf 95118293082253) (lf 878300894926897196) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 7527082315773431414812) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 15838961772) (lf 130305886822541) (lf 130305886822541)) (lf 958569)) (node (node (lf 29139004465157) (lf 1008918473160097859) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 6715398563727063498796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712789) (lf 1099009161364930670) (lf 712789) (lf 712789)) (lf 3473693)) (node (node (lf 1677893641) (lf 8264925050528321617936) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 819754093462863924) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 7231952421693516349462) (lf 1843297) (lf 1843297)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1286173) (lf 7896107262643771342864) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8265096208204882935862) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 129754720993336) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 864780749122306076) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 4899512329) (lf 10403037198) (lf 4899512329) (lf 4899512329)) (lf 15906480301)) (node (node (lf 43433863667727) (lf 918841538044854318) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369129474180087824) (lf 6420241643651337650206) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 123159329702032) (lf 891803996086911014) (lf 123159329702032) (lf 123159329702032)) (lf 17249001695)) (node (node (lf 6641530511650192507012) (lf 7084234350616960499728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 7896071249239915102252) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007711) (lf 1044949471886901256) (lf 1007711) (lf 1007711)) (lf 3522863))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 7084252369413516525592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 8265105220901695832128) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 2097360) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 963877533110681628) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 6420178592157042720796) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 738675560972320788) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880275)) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (lf 3187075)) (node (node (lf 100615582834835) (lf 7895909104260166680592) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526453) (lf 7527082325669036064814) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 936830095883141134) (lf 1810525) (lf 1810525)) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 774708756306296856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 10402988040) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1153049061244076102) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 86866653634590) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 7895981168451274506268) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 1098963531296833558) (lf 114912724082885) (lf 114912724082885)) (lf 16577880279)) (node (node (lf 82814444134824463330082835) (lf 963877535526600768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 129756331991148) (lf 135804116164807) (lf 135804116164807)) (lf 3195149)) (node (node (lf 7896026205551489900690) (lf 7379472327789397770256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 7896107279136445759534) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 90169885884436) (lf 6510338135) (lf 6510338135)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 1008889885857439768) (lf 10134610055) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 7822203197156533583896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960235)) (node (node (lf 112710479093893) (lf 900814494413422636) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 16509747227) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693418338862825528)) (node (node (lf 86321931657363) (lf 117660831105102) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 7895990184446622285868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712777) (lf 140753864188020) (lf 712777) (lf 712777)) (lf 3440927)) (node (node (lf 101715094462613) (lf 810727102998806544) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 864790089736650804) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 108862657576996) (lf 123709958095056) (lf 123709958095056)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606860) (lf 8265060158517142978576) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 7822320312737077985344) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 108864805060676) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 900805692213452828) (lf 84122371432581) (lf 84122371432581)) (node (lf 101166211170440) (lf 8265042148516679974936) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147973) (lf 828747553117241358) (lf 128106595147973) (lf 128106595147973)) (lf 16040943791)) (node (node (lf 96216999387275) (lf 1008901980485435427) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 7379472335485979164702) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1071947981182058534) (lf 14430150867) (lf 14430150867)) (lf 17248805055)) (node (node (lf 7822230220957683957892) (lf 7822104113566684741648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655833) (lf 8265042159511796252716) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 78074720927756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 4630683653) (lf 4630683653)) (node (lf 122606218043535) (lf 7822122132363240767512) (lf 122606218043535) (lf 122606218043535)) (node (lf 614467) (lf 8265096220299510841420) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 17181818990) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 774706000279396382) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 7526983236581629083676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214667) (lf 891797948303196180) (lf 5302214667) (lf 5302214667)) (lf 2007157)) (node (node (lf 1140957193) (lf 963870381587324982) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 7527082316872943042590) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 1071964473856475204) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293443)) (node (node (lf 118208171548823) (lf 6641539514444890226704) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 8264952088618760306734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820749) (lf 101164599672846) (lf 6241820749) (lf 6241820749)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 819738699561877528) (lf 2617319431) (lf 2617319431)) (node (lf 12148121765) (lf 7084324427007554584600) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 882790748243132424) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047)) (node (node (lf 95117487743115) (lf 963857187447791646) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 7084333436405832597532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 12349300792) (lf 112713566560397) (lf 112713566560397)) (lf 16577650871)) (node (node (lf 14161207443) (lf 954873077803057219) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 918821190637289502) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1071984265065775208) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 1253401) (lf 7895981161854204739600) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 135249863294996) (lf 6376054815) (lf 6376054815)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 878288799225069596) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 7084360455804573614104) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 828747552983023628) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040943787)) (node (node (lf 7526974222789667537028) (lf 94568939372588) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664227982) (lf 7527136358968959959068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 2097275) (lf 61028197523471) (lf 61028197523471)) (lf 17248985309)) (node (node (lf 117108525670547) (lf 963886874261880899) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 810742496161595436) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 90169080578056) (lf 794709) (lf 794709)) (lf 3195173)) (node (node (lf 101165338640532) (lf 7084369458605781860368) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 8265060178308352278580) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 135250937036836) (lf 843877) (lf 843877)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 237595) (lf 7379562399781945344016) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 130853024677926) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 878297595318222876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 7527091320773662916632) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 1062934733606715404) (lf 4899528773) (lf 4899528773)) (lf 7315497005)) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 7822338307344378200092) (lf 4362461201) (lf 4362461201)) (node (lf 12322920488879339913230) (lf 1044925283906158628) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16443613373)) (node (node (lf 99516071190661) (lf 1008923977362178134) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 7822239236948668891180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794649) (lf 135249057988616) (lf 794649) (lf 794649)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 990878240020267148) (lf 8265096187314162008080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564831) (lf 7896125303430559924288) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 134153707094086) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 85767142006812) (lf 13490004101) (lf 13490004101)) (node (lf 127555698196616) (lf 954846689524039704) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035269) (lf 1044920335231418382) (lf 128107132035269) (lf 128107132035269)) (lf 909417)) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 891813891691561016) (lf 1744981) (lf 1744981)) (lf 140753998954686)) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710617616408) (lf 963864884029276204) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827027) (lf 107761535320076) (lf 1827027) (lf 1827027)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 1008885487811190800) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 6641539518842936737816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 90170356359204) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1044949475108126776) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 819741998096760862) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 6420241642551826022428) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 10403102742) (lf 1679437) (lf 1679437)) (lf 16443547829)) (node (node (lf 79724123619464) (lf 105558351306816) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 7527091324072197799966) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667591) (lf 1044943975603830854) (lf 7986667591) (lf 7986667591)) (lf 3547567)) (node (node (lf 118208171532435) (lf 711647911196475408) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 8264961095818015064110) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 134149948997646) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 900827138058944536) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1071941932593037320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841)) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841409253391) (lf 8264925057125391384604) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 13288562758) (lf 130306155323533) (lf 130306155323533)) (lf 974953)) (node (node (lf 29139004497941) (lf 954875276826345539) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 8265096195010743402526) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 1099008061853302892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375389)) (node (node (lf 1677910025) (lf 7527055287578597376016) (lf 1677910025) (lf 1677910025)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 130851950936086) (lf 1827031) (lf 1827031)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 1302683) (lf 7896071233846752313360) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143287027277828) (lf 819744752848519196) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637733541) (lf 7527136356769936703512) (lf 15637733541) (lf 15637733541)) (node (lf 4899528713) (lf 140747891376140) (lf 4899528713) (lf 4899528713)) (lf 15906676941)) (node (node (lf 43432789794827) (lf 900815587817930787) (lf 43432789794827) (lf 43432789794827)) (node (lf 532525) (lf 1008892084881047580) (lf 532525) (lf 532525)) (node (lf 123159329734856) (lf 1107975678689460260) (lf 123159329734856) (lf 123159329734856)) (lf 140753327849660)) (node (node (lf 117108525670533) (lf 6420151563962208682000) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 936856483759947784) (lf 1007709) (lf 1007709)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 6420169582758764707864) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1008911876090347584) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 15839395948) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490135177) (lf 954870333855924252) (lf 13490135177) (lf 13490135177)) (node (lf 11611234443) (lf 8265096191712208519192) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747652) (lf 1107970730014720014) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 963869282075697204) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 7379481342685233922078) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1098979474550980664) (lf 64327135043605) (lf 64327135043605)) (lf 2105537)) (node (node (lf 47832447049751) (lf 7526974222785304559632) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 8265105209906579554348) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 135249326424076) (lf 1728667) (lf 1728667)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 878287699444989976) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 711652309242986520) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 698134917183275016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1153030369411907652) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 7527046286976412385308) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052438445024641036) (lf 114359612391446) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2023543)) (node (node (lf 114358941237384) (lf 954870336271843392) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 1107994370387132486) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 118209782145159) (lf 6420241635954756255760) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 7822284274044454305838) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1044949472289554446) (lf 14832738461) (lf 14832738461)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 698136016963354636) (lf 47834057990151) (lf 47834057990151)) (lf 15638241481)) (node (node (lf 112710479126669) (lf 819749701120606252) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971407) (lf 810733700068573212) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 15838699628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852597305)) (node (node (lf 46731190509573) (lf 1008918479804039244) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855654) (lf 7084333445201925619756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 1108016360619688046) (lf 5839167513) (lf 5839167513)) (lf 3522845)) (node (node (lf 3825410069) (lf 6715425569931664982032) (lf 3825410069) (lf 3825410069)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 9076626829067826954262) (lf 193520556818524) (lf 193520556818524)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 10478020865789331144716) (lf 8265042144118633463824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 8265105215404137693238) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 134152767569976) (lf 1925315) (lf 1925315))) (node (node (lf 10268778631) (lf 864776894858919964) (lf 10268778631) (lf 10268778631)) (node (lf 15637880997) (lf 8265006119719660945432) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 9530466318) (lf 57729259970569) (lf 57729259970569)) (lf 1067481769849749676)) (node (node (lf 81604190059559036492267526) (lf 95668451000366) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 114360350629926) (lf 1728595) (lf 1728595)) (lf 17249001663)) (node (node (lf 7822122132367603810436) (lf 7379382255796850196496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 1062963870396416008) (lf 778267) (lf 778267)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 878300893047848976) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 7379400274593406222360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441906360) (lf 8265096218100487585864) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 135255500439656) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 1008895937198424092) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 6641539521041959993372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 747682760227078164) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880243)) (node (node (lf 9346855575561) (lf 864791188510081078) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 8264925058224903012382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 114362363895876) (lf 134704470204565) (lf 134704470204565)) (lf 3195139)) (node (node (lf 118207768879251) (lf 8264843985735028801552) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 810743595673223214) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 82472901722126) (lf 6510321749) (lf 6510321749)) (lf 3473723))) (node (node (node (lf 1105927) (lf 878296495538143256) (lf 1105927) (lf 1105927)) (node (lf 10773132750418740527108) (lf 6420241640352802766872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 738675560167014408) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1062977069367787624) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 107212987547678) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 8264916049926136627228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323595) (lf 140747891458070) (lf 130306155323595) (lf 130306155323595)) (lf 16577880247)) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 130855843618926) (lf 118211661586583) (lf 118211661586583)) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 7527046280379342618640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 101165002326036) (lf 6510338127) (lf 6510338127)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 1008889885857701912) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 7895990173451506008088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 9396248588) (lf 127008023060679) (lf 127008023060679)) (lf 15906726091)) (node (node (lf 112711552835717) (lf 900827139401121836) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 7527091322972686172188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 16510050422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007731)) (node (node (lf 99516071190675) (lf 123156241842254) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839069209) (lf 140753998405750) (lf 5839069209) (lf 5839069209)) (lf 3473695)) (node (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 13959987236) (lf 140752589668572) (lf 140752589668572)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 954842291477528592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 7896107289032050409536) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 13960249412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 900827138327379996) (lf 9731907717) (lf 9731907717)) (node (lf 127555698213028) (lf 918817892102406168) (lf 127555698213028) (lf 127555698213028)) (node (lf 110514274869385) (lf 882790748645785614) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023)) (node (node (lf 87420906365063) (lf 1008901984982138926) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1098969578946330662) (lf 16309199059) (lf 16309199059)) (lf 16577847519)) (node (node (lf 7822230220957885309060) (lf 7895891089861657165840) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 918828887218683948) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 81373255860236) (lf 1827037) (lf 1827037)) (lf 3473717))) (node (node (node (lf 4630814725) (lf 900809545336029200) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 7895909108658213191704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 135256305746036) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 711654508266242076) (lf 4094009381) (lf 4094009381)) (node (lf 15772262603) (lf 114359612375060) (lf 15772262603) (lf 15772262603)) (lf 7852433461)) (node (node (lf 79724190736521) (lf 1008906378532118582) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 810734799580200990) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 1098986071620747332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326211)) (node (node (lf 100615582834823) (lf 6715326490739862650896) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 7084369475098456277038) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 108861181181966) (lf 6241820701) (lf 6241820701)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 864774695634100248) (lf 4764803079) (lf 4764803079)) (node (lf 11611185285) (lf 7527046284777389129752) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 891797947497889800) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015)) (node (node (lf 112709673787531) (lf 963877533244899358) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 12349038648) (lf 130305886871693) (lf 130305886871693)) (lf 1112522164304265398)) (node (node (lf 14161436819) (lf 954873085252239432) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 1099005862830047336) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522835)) (node (node (lf 13745439023113) (lf 8264916043329066860560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 1008901980485697582) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 17181081620) (lf 6375989279) (lf 6375989279)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 774708756574732316) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 7527082313574408159256) (lf 12282290311) (lf 12282290311)) (node (lf 1035937878814244998) (lf 882790748511567884) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15772246187)) (node (node (lf 7527046280383705464964) (lf 107213927071788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 864776895597117468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339946054) (lf 747687708499165220) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 17248985277)) (node (node (lf 117110136283283) (lf 963886881576763476) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 7822230229749414133804) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256153) (lf 101164197019656) (lf 6510256153) (lf 6510256153)) (lf 3227941)) (node (node (lf 828746454143238280) (lf 819734302253563920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 1008905279020580916) (lf 1548469) (lf 1548469)) (node (lf 843843) (lf 17181212708) (lf 843843) (lf 843843)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p28959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea62a48fa89f6718bc0474fb18c9213f42394faf8c2a1a827d4c43b0ca23ea47d6c3611f15150e20d8e728a7f14fc2d085429eff01ac7bf44678882119a7d5c65100d610ec1ce85791f163ea67bd84748fab04643ae87d49f4f172c1134fa58b5a16a42af4f97888201347cb4f7f9efe3dec1b1c24b06c53e8e1a581989f431adc1f14f9f8c22184c0144f9d85be04b27cdc43b06d63dcc7c58f7b9ef61f5a7ccc4430c5e013424e8f9789da1192275c4eb09ba16ca7cac6331f2915562aa85b29037017c7bf48198d660f8a326c7b910351546326843b1ee615443eb86d30ffe20621b1c64f06c5023e33a8696811b10941f14001811a00040474f95893a19c27c9c4390066114a7c8c6750d413e3e39a87729e7f0ad41f147cb9e7e1f2a7c6c0330a553e2e125865104ed3e2621385eb0e4d3e1e17082749f0b10ec125865104ee11d41ae85450dbd3e0e16f81329f031f5c7bd82749eff10ec326854708e93df621385eb04853dee3ff878c8acf0b8c13a452b887218a429584528acb15942d385669ef314742b14f778d5e18f430f4f758a5a114a740c4411d01019e1b580669ee719342a88474902f022c3a6c7ff0e990e36330807309010e2e1c583d70719019e12580668ebb205c3ae4f71802200340e84f6f849609d47a1808a80cf191c033827688fb110c23e4f6d80f211fa1adc26303260d5e1ad83d106ad3dae0de85e90ac53da60c285cb0a79076625386330ce107560ec801903a939067208dff066a377a7b3c15703291e4e3e387928a6714cc2d94f65817203ea1bdc1c502b60d641de437986f60de41f14f63883a0e127b0c61d00513d7e0ab81d29ebb043434d8dd084b3092401b82c704b13d6e0c883549eb302e407f415d841e05742d94f5787ea17ee20d84328bf317ec2cf85f88f4f207c3d3422b841a08aa7aac213041a03f27a9c51f0d753d4605c812a9e9f094415780289e7b017c79e436386c609da7a6c2df0d413d2e3288473887611ca7a4c43b00d611d27a3c3d507c20b4a7a2c24f0cbe187a7a1c7850e913d06044877d8efa3cfe411874a8f2f205c3cb4f3d887611cc79dc0890fa31f4441087489e7304bc0404f378032007c0954f35855a0bd2799c66705411ad630f86b50b653cc667b86eb19b92076205842a8e871d0c40e445188721142797c8210fa13cb62d285b109e13cae12482589e530bd43504f2784f61a82792c6530ce13c8e1dd81949e4333dc3738cea8d631ac42d94f1f9b5604e46e04f1d8d921c3278dc157032d3c6621382429e2f12ec2dc84ce9e2b06f42f48246820b17ac21387288203040400781049d0f107c7434f138b8e11542784f118bce1b743934f0f841210440d182349e1b08242098115046d3c2e36286c10c3d3c2640388090f85090e10782429e0f106c2f187310e4e196c1fc85c30e1e19d40cf4f058bc61cc4781c41b0e5110de2e6870e833f1c3438786af0c6e187a0ccc1990022067a21ac437079e10d239cc74b0e6f002c39c87369e0319ec262448380fa110c2ae866109053bfe212872a9dfb188c12c4efb88421c9277cc32507c53bde2e384f4901f0c741c347af901e1eba77ac441049a014c0144ef38a3a16ca772c49d1dc93bc615682d28ec3208c3b04eef995616ca776c64100a611923e6c7ff0f993bae411877c9dd31abc36f4ee789423b9632b8ee28f0705641f147418e821e0a061c21301853b8e221847e8ccb110c3324ee184be00a23a3c7790bde1d1c4054ed18bb2177c5d447719da21dc276fc5011dbb1d143bb4edb8c761a5a144c2890cbe198c39546658cca11fa76cc24f05113b5e0ad81d09dab055c0e84e6b8b8a39aa769c40104511f8e2eb85bb0a0217bc3f18ed1904e2002767c18f02fa00a2766c179031200a2765c2ad05f508a62e582289d93171c29d4ec78886120a75ec20d1d793b16127866505113b0e28e85408eaf205c3ab4ec1904e1f8a75fc72f0d2a2e5a3d0c7470f411fd641187ca8fe3209c3f847e98e6a200a3a2c7450fd11eae3d585528fe71d0c3f947ab8fea20243d547e78f4e207c3f34eb1841a3ac275ec5cf07ee08aa75dc7cd0ffe1e0275cc5cd09ed39b62e78e6c9d6f1e7440f876a9d6317447584eb5855a3a72759c20f042604aa758c40504553abe15682f69d5b19543384693855a1a4c13082d490271d144094eab877610b2754c3b71ce13a9e1c783dd05fd3a96128825307c53a8e15682d89d43100c34a87109d3f1ef4215479188123a223b4c7bd0e6b20943b442ab8e6a1e441554e9d84ba0fec1694245824e09120aec15d04853a6e3de879b904a1e6a420c445088e16ca41fc841107e00a274cc31906753a5e26c85b29d2b0c74749c2ad07f60f8a748c30f06262752747c5170b653a361fe81831cc93a2e115822707fa066a744c31906e13a1e10781bb04853a163298e838c6219c2740c63d08cd20363bd878590421e12098c1150d363712097c12f002e04c23e2c7470f891e563a387948c031cd440686009cff055c0144e7d841e091273dc51d0a7939e63dd8e77904e1dc273ac58d0a0939ce1da8e7187e610b2737c3fb05a939b610680f91cd710041154e698bae17ba114c20d030a08a2733c6150c1a083c12181bd03761b7a732c20d0451398e10385bb07d6086a730c2090bb2103411a4e5f815e080a72ec4bf09dd) (ReplayFast.packedGroup 6 0x1192844c42505e917e639685f8a10f14840b0508587ea420e20d8eaaa103106c1fa907f8e5e10ca83ec25d20f241ee37d82d4a0f309741a9507787ea416283ac51d0ac141ce0768eb0a0e312ec282506f83160d52836c077005141ae07882d8a0d33b74282506787f24162832c25505a5418e0b3821aa0c31834338505f86b20f7416a505d8a3a14e2398c7310865416e0c88e64a0b3105c2195057834e0dc282ad04f099d414e0b8821ea0a30eec21a504f8fba1db2826c4c50b653dbe0288f6e9ebf09e417a47d18b8a08aa3a8c415076210c225ec05d091e194404587d108e90da6316900886cf07cc7af42bf80b204ec042422383d6401c3be8000835701240ce820d044616ca05bc24908761d2c3a48eeb0f0a3cbc7958f8b08e611d415f82bb06d20d9c0d587510e6e12f405b4e7f80ea39fa825c65104e93f36366831d1f994126804813d1e81411e3a68000a08b0564194504380ee14d27dcc0751f72076a820c031027a3d04817503f8a6a0bcc0e68132a07b04f40004ff39fe61d2a81dc0791fa13f662978fd8a07316f428287b58e8a1ed27d7c7490f0a2022320c60f1f5d095e197825680a7190402950378c560cd404290358efa096a7cec62d1f3940ce2f48e7ca0631acc194502f8c464022816c0bd1e013a7e39d8e9e856f19f415b502b8c2a18143664fcb805a01647e5502982ae0d1c0cd405380a6119a40ac49b1029409e3168ffca04b18cc25388149d0301447404815809a2052811c45308a216f428c902189a21f743da50118c6640422b3c64b0acd407e03f8ee4a03b192c40350198662406280dc62d08a1404e32b9012a03318ac12d5017897e1a027fdc52d1ff540560448f4304e9404e2508f6ca0231274232500f805a04dc806c0591f621f44043500b8ea6036209fc06d027e02e476c5009806e0b047955007807a0cbc12d500587f63a8a801c18b1cf540060db81609fff00fc3168ffd065e1f3c3a0825a9ffb14b4229478f8f1e11d27fdc62d1e563aec2294a15942a265c0d289c29f8f173c7324f9d807e114c12d85271f8d13e602e8fc889e713cc2d184f89db3194403587851f3a09d229ac2f30cbe3b62034c0690a693fe63b7821c9fdb0b3433c8fec8fab1054217406580ca3ec417287d49fef161c2b88aa89feb0c947a94ff38fea11427f8c2b50c3d3fbe29b84689fdb02ec15b4feb8ca63e427f4c42107c53f9e1bb81d69fcb0d2c29c4fe38cba3b1a7f0c4271fbf17ac73e4fdd8cea1ffa7edc17f02c13f6631484528233069c23a400b801604627bbc0470c6611923b1c3611eed1d863b087628ebb27d41d08a0a80171d740054fc58b8e3eb629d85ad09e13eae2f582409d0314dc7404fa98982030a7cdcd050b653a9e20e8ea69f0b0f741c7473d8e7a1e3226ec0bd09ba3c027c0c0631f893dee32382749eef3d2c7bacf7b1f153dce31786709edf18e42324f0781b600a277ec5e51cf91e3e3ec878f04e93afe0358f8486f7055c1bd4e8b80ba3dba413c72d1d7d20961068e8a904719247c0455180d21542410c5891f55207e0358fa88513093c144481588823f62404c0591f89201e02e8f868fff11047bb47fd80d63e6a3fdc43b1ee51fe60358fac8fef092477e47df9e0e3c1210dc207043508c61048230846f082411b42578492095a12dc24904b50876103821c843f081c10f4217840e085a10cc2070431113e21c844e8f230e4c3c84239841208e211ac209046908ce104823284e3092c1384475887611d213ac24b04e909ce1258272848b108c1224471887611c23e3c4931ee905563e381548f5b1f1c3d647798f8e1de23b7c7c70edd1ee640488068e7f1ee439f474f8f721d3a39ec7ff0e791f5e3ff87d68eb31ffc3ac40b7902a02da3eec8150fbd1e7640f879c8ebf20943af473b904a1cea3dbc8250fb91ece41387b28f47209c3d1475590461d52399c8210e6516763fe859c8f6b1fec2ce47b38fee16723afc7f90b390f363da83cc8ea31edc1e6473b8f660f320aac75f02a902de3a880b680171cec00547338e66002a39ec73d00151cfe39f800a9f4f08347d34fb180ca3ec27c5c06b1f150e36221838c9037123c40d4f6d88863db212cc62704b13d2e0358f4a9e2b083c78a4f01888a3c02786c5df1e1939ae1068e6a82c308440b042b784a20ada262c445098908961068224844f0834113422d841a08b2136c24d04d911a622084688903110c240432984a60ca2120c20f0481091e1078246847f083c11f446588821192231c44108c53eee3308fba9e2310847884ec580fe3b12776c4411dd93a862e68ea09fb313942324fd787ba0f641c342dd836600a216bc2d707a60b727eac49f1dc53dd601e8f749fa701cc7e8c65d1dc53e5e31c8f969d2b107474a4fcf82b6075a7e3c32b03351e3e3dc878e8ecb196c33a861e8c9b19343b247ed904a1fb27bac4390c423dd229ac43b1f8d14ce29a853288a710e42294277849609da7e6c3ff07c53e061258fb105d23e027e5c13701113f2601781ed01153f1e2a484748acf092c2b34fc58c8e3e1a7e1c0bd0b653f0609e80888ab73d0c04245558ab615527dfc657090a3b8a7dec6570ce13eee221807d0aba120223fc657088601cc23f475b90421d6a7dcc01f02653ede24286709f6b196433847b1904e1ec41e64f958cae3e527c3c24b1f0d)) (q (ReplayFast.packedGroup 6 0x31ba47fc8ff2266321a27ac47307aa0f8416c85b104220f6c2d2821309ee1104014824f05ee1ba4479913511fe13d464348ff85820b1468448f391e60b941708d1c91e716c42d585a50b5e326c1718eee8dd3084c107813289eb31ec6378c7905c20b0c89a447388e60f541f082d90dd2084410984f505860b1463c824d0052320c16284431902084c10882c318f23bd463f8c7b11e601ac3288c65189e00cc24588c091e7185c30883e107b63ca2460c213041e04cc75982df026a4052342cf43011113d61ea83e105b21ba423984f50b4a16c427b868511f2041c34c821107b6084c1078cc11aaa0934014860911fe230413685df097639cc28288f30fd610343bc82369aab1a6410883d5041a1694109820f1aaa00a447f88c11106177c25d829d0a0a0e443f587c50e1e1cbc6a488f29aab1a641ea820d0b4a083c47e88bf10fe177c25d829d0a0a0e443f587c50e1e1cbc4788d4987d623ee206842a91f3084410988f911f600a269dcc83099634da660cc6519d11a161f0821107b6084c10782f5226a23a401488fd117e1a1447c48e9841e23fc47d88c10d0b045464f84cb18dd13d623983d507c20b6437485b1042208342d2821308823bd4014861310fe23a46b384f511f2330434280ad105e03346414685890a083443f8685190631846fb8d4501a244f2474c3d507c20b641098211088200a430586e90b62169423284f50426084422080290c32184c77a83db11d20a84632911f0d4131960a18eb291d3184c305867088e70f541f082d90dd208441098c871a3611cc014824d0c16184c68482c118ca34ec6608d491aaa23a43c38eeb205e19c46ad4d55849a321c1ea83e105b216c42d28d5511f213d46b3c4a709520a826aac20d10fe0934066882f015a0a842538d5499833b8c24f849d054131961ea83e105b2346c1268d09190e0b04106887f0c2616c42d2844906d213dc3bd88f90f0a03346aa882f11d235247718ee7189702b415048e98426083c328806b11d111ce1ea83e105b21ba468d8c870d32084c1078441088634ec6a480390ca201ac2398d09058218b47958c4b0ef511ce68d84431a9201ac32884411a7600e43048213041e09b42398d5b0532319409e848b01121d24625c78511d33e1c13a8f83195111ce68d84431a9201ac32884411a7600e462583e1040a08341ed84890c4233046b387cd0fae114c228847308ea16f426485190bb61d7c3f28505020e0b8417a888701aa23a26b3c06b0ca2084c107878d1f0209d465482df1aaa34ae0a181289983110469d84431a9212243338d1b00d600e463282a5027a0d1c1a480891982359c3a587f51fb11ba62d882110b4a084c1278029088213dc89b8c8722823424145828f1a56356c3748d6b0e2635a28a0c4411a7600e410682c111f6220c066913fa27e356c2208d3b0c5a00e42218d4905263194245913ca27f20c42218d49088234ec24487f711ee1e04056874d18ca017c04451378b4a16c422084f722720b0c47d913f226e16942d8844109ee0b0c47d913f18fe00fc2218c810c4e197c1ea871105223a0c63e8293090a3cac627878100be07c440b513f8c4e110c220865f07aa169401b84cb1a6a1aa469c87111d060a4c2428c5d227b017c8245139888244e416288fb0996340c147913b8d5234e289ccc79051e44de3548c84a26b084410988e911ce00a2899c2c318f144c6109820f00020afc09a812b18dd44be0d282329e3b17241ff8f1ca25b035410e512b84f20ecc1525129877207fa827c5b901aa08748279110a24f18e431b8538a24b10241b6842b22471e9c3df51218cf616ca88fc251049e0bd288ec5cb018216ca88dc5bb20c54466758804921b9445e0e381cb0051445628e853aa2270acc17d51118b7242c2887c6c30d8e187a886c41f0bd20734121510b8c1e180c3665109883e06ec11f51078bd206f412051058bd206f412141c9883e072411f51038bae44062dd90f921ff1fa42f750fd8c7a3a0423380f5045943ee2d685a90ac543e61f880cb043943de28a84f2a1eb101438650b58ba242d286ec5d121b943ce31f826ca1e3174474650ef84f60a7213fc3b304fe0a7217ec5e70e4d0be617e83d905f13e9e0c28fa6a18f0ff486350ed84f20e2a867c6dd219d2fa61d0839b17d143ae3678726a1d3061429d50e784f23f5c17b50e583820802871c4250e5143862e28e8ca1bf03bc75850dd880a399286dc4051d62139c21b50d982820bea86bc10b211d17d62f085f4a0ff0fe483f50d58a4a0582841c3f72105434e1fb8eab882e3aaa868c3f90e1d433e0e18388a19b1e7419c50cb883610c63978430a1931cbc38650c783060892754c4171d5143161fb907ea1870df403d8ed4a1831adc82250bf87e610c285ec115211d42ee18c8397067142e631f863b0e213af60778ebca0ff106c83f50b787f241663979058a16b101438750b3880a08a2858c4bb09a142be1dc8202a15b18dc36690ab8c2a1a5a854c637011d429e1d7842ca14b097418f8350a14303a485050a3855a109417d50a181ba00a284fc25d053942762d484f4a13718e423350998da21e423d0c33b0f421fba84ac5c32129425e25d84cca127171484950958bc61cb42fb50939cd6399402480e102ea00a2848c26f06dd423e20885dd035e1b4411c8371211b1e9c3ba508b8c7a) (ReplayFast.packedGroup 6 0x23c26386751dce194c29a8d351902356c3e784510c5218b46a68d05051e35d47414d5b827a1d3c6ad8fcb0dd232826bbc37f19d5318e1bf8c6319d535ae2218ee09ac7017c79d881a9aa31c4c6b14c6387aa0f841698c63052e3cc2631cc6306fe00141ea83e105a618ec6b5821304223bd4147825f04ba19d43298d2b1dce0f8410883d5041a0f6c2d285af0d421c4c17a870d1d661b3409a853b032a077400087490f0a3cbc6a88ebf1a4535d61f083db0426083c28486a102560bd2631c37f000a0f541f082d30c7635ac6318ee71aea0a3c62c4d7598be0a5c62d8f7f1aee31aa6b5c21304223bd42428fd11ad63c946314d6b890a35ac2458f251a8d35ae2428f251a710dfe00283e104220f54109837f1ad635d47b08ef505a614d27b0c4851fa2126462f848918b935d6630849906fd35c663084971a6d35be3538d3c810b1d2c04244c98a32132481c4d6b8d4e33c26b3c6a71a95356e0168fcb0112328402e82f31a2914d631c85348ccb19941504d2f827a320a66bc13d18e932de09d813d18dd019605a813909fa01921bfc005196e0dfc3768cd69a1f07740f881ed1a4a32ec0278d66995f01447b3453589c6023a1bfc0050422084c37986ed0dce356c77a8caf1ad6322c6978d0d20821a9c02e80591ada347c656837f0a6932be6468d0f20821a9c02e80591ade34846438cae9ad7084c1088ef508821bec6478d1120821a9c02e8f609ab734fc37d8d42996f00143768cb719af31a437d8c6c996f001437386f30066356c65b87c90f0a3cbc3538d711aea335c6b5805f1a6615e40454f9f9f3e197c32d8d209f3f35bc3318d1c99af335c32e86611add35d602e8275061602226b8c0051ab61a9c37386430c8a191c66b8d6b9a96353c3898d509ab700cc37386ed0c421d2c3fa84530d4e15b46ad86450c8e35ac2218d749ab71a9c6b887491e5e34cc6ad8d6a9ae335c437d8d6c9ab7110c35387490f0a1d2c3fa8d751012017413a82df0dd232c66588713195d34ce02f847499af16ac2d782131d8e335c69085631ade323481f8fcb195d335e2418cd70e2632246ad8cd299af335c6ad8c8e99ab1c4c6994cb78066188422487c708a614ac2938cdd1fca04f481e808903ba335402e820d1a3e3e8c65b4cd59fca04f4044805f207a079c0ee82110426093c1458cd5197a01547cf4cd5841a083c66a4fe5841a31c4645834b033207740fa808b00b631ca66ad0c303320d2c66a4f9f888600a27c1c03303e240f48984d778e2631b26bacf8d1ae735dc6b68d730e2635d26bbcf610df635da7b0c6370d5e1bec6b88d231d0b19d47a24d6b9aa21bec6a64d698882110c2594d67842208342d285af032e3f940ca4d658c722e626adc1e72079355630686969a83099c1694d2b8422084c30d8f609733138c23248f980be14b60f8808a89eb08441098f9e8997097c02a44738efa02121b1c36304b10016676847307aa0f8416c85b10b4a16bc27a800511f234ac023804309ee14ec5cc80a1099634dc256913a89970b142658ba113ae14b409c8c9118ca32fa5ccc5af0b4a011c021853b0b6213dc47c82c51a82132c5d0852d17323f4465e4d41808e338269dc0b5027203625ccc5b10b4a112424384f7173134ae0028c549a37203412c48ff99ca122467548f98b620f542d283df189e011c022804309ee23fc3548c8511f2346c69d80a30536297c63e835107462dea68dc653095a3a0a47ccc7118f231fc1ea85a507be16bc64583590a8223e2002c00518e9342632888c0800b001448ac6a919d50d8e3c0874d207900161b184f508e6342431390090efe1d5c09e82c50056245406c8005209212147424cb9891e351248ac627005624540288cb9090a129c24e904900be351265cc62720121e043a68ca9197e07b481e82bf091e328c81d8d449953194c0ec4915899618c431386531a7619c424284a12092017c69a436389ea04f4162847300560f541f082d90b6208442d285af042624546548ef5009e18d4131829709ee342465c84cb1a4a344c65d81eb00ba02143a4878506c63504357853b0d9932e63298b7b1d06121468d8cb7197632e402e862507463fcc0424d1b841a2b3c2d285af02e214ec5d04d098b4a0f543884ca980560f542d28cff00ba1c4409e8631195237dc32981d90ce2340c242862508a233063e580889953194c2658d0303b237da48ac4f5051e2454643c213041e0bcc0994915922a04f41628473005632646fb80b519521d2c3aa80d90996340c2538c86995300ac0f882be990f020c26381470a21245614782911a0123e6297833516fd0df61be8f7091d31ba40a348878426083c69544f58d4a33c2239c211042611cc27a824d1dea00a44748887058a3552443c5a50b6213dc1f0820d07b6321c6b288f905ee346c171891501aa221a47cc28f0d4e356a474cced07aa0f8416c85a50b62084c10884f51dea13dc126802904aa11cc1ed913905ee23a227ac47307aa0f8416c821107b6084c27a88ff11f232a417b824f005233046848d558d4a3222684c4cb1aa9330647f820d1106321c68480cd01a244fa654c8ff0422084c1079135198223a46b28d0905c60b9401b8d1b1952093c0948029026a44fa474d1350426083c0998211042623cc1278029088223a26aac4410d4a34f2660d1350426083c64482e50266))) (q (q (ReplayFast.packedGroup 6 0x39cc47f8cdb05c2192a3bfc00503b233a40238ce103b233a41558c75098e00e466c82c106d21dfc3ab8d3b095123a666c8ce1110f00fc31688e906d112a66328c94855707641558ce9013e1442155c21104260aac304860b00510aae00281d907c208441ea8213095200a430b888705320aaa443c213042212a40148617000a1a5c1098211095200a422184f5000a0764674804707c20f541ed82d3051a2e644888d351a26313c17b8d3d110e0b8c48c8c9e97330f841ed8b990886351c68c83e107b60bdc6ae888705c6329c48cc4fd1231244622183e107b6314417b888711e624442448d6698a313d4627c3e107b62e6663282f51f2112a600283e107aa093430c82aa808f18e402384a9173123fe47f8ce0988b185c30485090d2d23a675d84508bef1a9c6444333866631d2297c5b10b5616942d78c8105823e6a278ccff05c232621bfccff1f02341a199c2c119b10c561f083db06650aae169869683b30f841ed8213041e07641558c611a8a34bc18a8d5706fe0bdc68b813305c6052c65184fd13d10dfe0ec8c610556351402f88e91a5e320c1bf8d530422084c1278c451bee0b041488d2909e214bc01484411a6e122c2fb452f80be14bc028848b1a6d13c66948cbf09e211ce23982568a5f0b0404490490e9618b47758d3704ae14ba622c1d906fe0a3c6a94315988a001433a837f03b20aac6a986530d4231846a2805f11d20f841ed831505ea342468b4315800a0dfc0ec8d5307c20f5418a828f05a50c563178fb3062a3cb2622c1d906fe354c00284851ae923a610882130c523bd418d483587720a7218ac4410ca60844109824f0052116433842ab83b20dfc6a982ab05223efc18a46e9892a34da18ac1d91ab20c5477282130422110c155824f005200ac00286e918fa31fc7c1874b0fea14ac37d8c8a8dd30c5477282ab03b234dc6948f830e963bac1b4828f1bed0c5618a800485570aac0ec8c608ab702247a1856685570aac0ec8c82855735dc7df82aa8a5f014465f44f1997e07ac694444f80ba156c2b342ab83b234bc6bb80050c5e110c2d883e104220f542d28213055613c422786750d2e0b4c1268ee0889f00b468b805d01121d243c285671aad0aae7728d7683b30dfc675844f000a0f841ea83db0c5e076416982ab189e319c41a852f18be0a3c17b8fb700ca1ba4628483584be13d23cbc6550e551b9663d8d1d1a2a019464d46739e1239a2297c24d0422084c6b542ab87aa0f840ec82d3089e0aac14788f3196e0f6c17d824d0422084c12f8029028e20d2199c2f70dd10c6e016803318fd0aae1ea83e103b20b4c227821307c20f6c1078133051e0bda0ecc00503b20aac66b844f000a07641558333063618bc1f083db0a5e3ed417b452f889e00140ec82ab06660c6c317852f11d21ba41ea83db0ce627947de87548a5f1ba40a3864286370f841ed850906360bec65b852f0c87190c184830513a519ce4798291085914be2d583db0e5e1ca2199c00503b20aac317844f07c2084410683db0b4a16bc10986970c2e1864014852f066614e4148829705ee01543748cb711e619cc1da83bb033119ce37481470c87273c18789e2866700142978213042218bc34b86170c3200a4015860d03b20aac22783e107b60ccc14782f70c8619c2325cb71061e2f22321c48509421ba465b86430c961d2c3a487f51e5e19cc7c68d0e8ce735346b68fb11959192e044867300be349a321c0010e961fd43218c7f1f1a322a321c6431f1a34f469a900f193d190e6a68d6d201e32b2199c0050b4a0f542978213042218bc34b86170c3200a401581d9055608341ef85af00aa0d4c199853903320774242864318f2340c686903d0f963e32321ccd70942190c339874b1dd6406469f8369191514be1098211000a18bc34b86170c3200a401581d90556113c1f083db041e1bec1998485094214bc37482f7051e0a44321812b090a04d4339864b1a2119ce0f880008c97323c3a58eeb06d2350a321cc7d1a4e3494680805f0bef18b4824452f828e16ac00286fb0b4a17dc2894333800a18bc830869683b318bc27186970c1a0762155c44f000a0aac627431b8a123aca155cc5d18ce0f841ed82ab051e0bdc14b828f18b20b8c62d8c6d0df631a418d86550dca31aa18dcc5b049a31742d285af18d20c6c027826318a61504297833317710c6e3178211042600a489a861706221a5c41a85090ce10aae633862f18ae190c63184c70d2e19cc1558291062b31b462d86fb0de231a2155cc570c5a0b04124843918ce31141f08205041a0f6c1078c5905ee0b8c3258369162a2b1c3bd877f053a033406387850c021e5c1c88315055609cc18d840d07d63a7a321cc570c86196432b8c5918be0b8c0358369101a09d2631c3690c5a00e43c087cd1f6e1142227c0050cea318c29a8d770c5e023c2638d5b051e113c6278c5718ba0b041b480370efe1d5c69d8c8718a1113e00286750c5e023c6ad828f0ca618a47db844e8eab123c24a8d348c5300c40168c78889f084c10780050c5e023c33a8d5b1d7e1424095828f098e14d4314805f089e340c63f813d0582022464f874b0eaa34ea227c62900be0014317808f098e084c1078ebf0a1204ac65b80890e961d243fa8f2f08a2113c2fe856d1a653afe0028d758c5e3c926adc6531aea19c2314c0050c5e) (ReplayFast.packedGroup 6 0x2243a487850e963bac3fa8ced0cea0314041820d0b4a16bc109810305720b443fb824906fe340c127865f088218e42348c511e1614f219acced041a084c6a284e7173205040818ca105720b4402c8d0501121df43fb41df99da19d4006804906fa0cd426380eb03be1fd4310cc6d0ab50df60258049001a0ae407481df1dd61fdc66c41df86fa0844107874b0fa60224045813b03ba339432284750a8a3acc0e98c9103be324a1bec213041e017c02e80591a2a32841798128866b012c024804d018a08341078101026a0cd43a580890002017c02e805b03ba34d465e8d051a2a3334310822306fa349a19acced1dd6192c65d8d030c46096c34b83350c6e34fa325c7f519da092465e8fd91a9a180631b86968493188421c820500be19140448f3d0e923cbc23a864b0dee1be462382490c01151e3a087f680cf0194033813519da16c42d585a50b5e04ec3538eef1aae2e640068eb280cf01942a38d67018a33b4102820d0426017c3228f3d01121d2c3a487f51dd63cbc23a86a7189a1f5c3258d3d00ce13b43fb87fd8572040a325c5db0c42192c22847d7989a176c0628205009a012c69e8d0b0c42406c325c4bb204514d62ad820d042614d407e8103028217de1688df68ab7139c2768d368a8f33b4015803300621a9c033c20d042634f40338d0a8a6b08341098c9f00ce32621b4c1411d65019e27682d102050196002806500ee019c630800500ca01dc0338ced18b60da429a8547005a17da2a3c00500ae011404487490f0a3dec171800500ee01d43254535800a015c0228c851a323574016855a80cf316c676806706d314d424785471a8d019e0328ced0cea001403a807718b6015c02287fd06d2320468a8ccd005a02243a487851ef6019c16f89111a9d0da6022800500ae316c032807700ea33b433a87fd0fae0da43898c8e8faf00b404487491e5e1f5c66348239a421c4c69147fd9a8e321468c8cd1005a19443fe80891ac21d2447b89108faf19140344369990a31cc63d8c8d09221ff2032cc5b06d201943eb8d4685570aac2d583db07be16bc35d86fb0e4d1f5e6508c8119da151c7e587490f0a3e0468a800518b2359a2a3cd45090a125c62b8d3480cb0da462d800500ae011403284910c8a151c03d87d7005a022479e87491e5e31bc41186a71955208e03d8c930d32208a637c00500f633b427e882319a6316633a865f1e4d208e02b87fb04de007462c828b1045316667686ef1ae5208e6968cd51a611f5e322849118de31cc62c87491e5e01a22a3c6450922001402b8ced07c20f6c17a8c79005a31bc63d880910461e3464487d70cea11d44888547191931e6002849100ae01142d885ab0b4a16bc04487490f0a31e464d85671dde358c6584c798922001402b804501121d24797878507b60f8417a8fb1092233b42d583db1f021b9433a86a112223e7c39386e10df6347a636c62108a101960028057008a3214653802d091e02243a4878500ca334403d8d1918d319444034065994e3214002848f00ca35740228057005a02243a48f2f0ff635446b0436998b6001402b804519da0f841ed86290a6a02243a58eeb18d20da4635c27b05e931a66a3852f0fee34121b4c00501060a84141804500ae18a46768c5b0a6a02243a48f2f06d231a463390410bed31a67c88cec86d3001404182a1050601ec02280570c5233b462d853501121d24797874b1dd6006c6838c85194e33441b4904900ca1fec69c862b1aba35847ee8d5e8a6b3d1c2478d47092e351469a85351acd319e64c8fb11a15319627e8f3c98c71b742b44c5b800a020c03f8c5b0541317e24d8d6498b70f6c002807907c201fc17a8ced18b60a3462f8c6319561a9c6534c6398b21d243c28c61101240746ae4c619a321a9c68e4c5f99da121462b849918bb125469c4c5b800a011462d84991aa5316e02b807f022f01f403c8ca3199e320c68b8c59005a02d4170811698b33f2c63a4c5789c63bb2629cd1705c2328a628c6390882014441f8c4f213611a427184b4989f14dc3768d0c9733139c7aa492d87aa169434b86370e19246610882130c2e186401449118cb61a8247bc2df0f0a09d208bc1170e9109c617081e506c20afc7a1827091d32034795483f8422084c127807f00512086316803f0eb73d04795411784961d6c3c2827504e2045c2ff81a90e65207e03b81328eff355c2b38d168c97352c66980a71a3913d678684a99cf210aa199c3db0b561ca2155c713033d0a3632e8f9083b3123c40f40a783ce152425e4045800a31d409c813d192a01b462a4005800a07646748c75027212a2002c1d9008a02b405383e104220f541098005005209341698333105d001667481d9008a128c0028047015e02b424283e107aa0834414882d18ea339414682d311d20354418428d851a0a5466d882119b9011600281d919d2011c1f083d507b60aac02282d304c2097c12e868d049a0a6414a84f51a56187c221864b085a23fc1088213107e24b44a18cdd01520e7c433464b800a0764674804707aa0f8402282d304be13d4130824d1a560aac346861f08860a5414c83db085a23fc1898942808b00140ec8ce9008e08441ed82130efe093431d8045051a0a6413680290886192c73988ff12860c3447b464b8886011c10882130c9623fc41f464b87c20f6c0a18c9505ea)) (q (ReplayFast.packedGroup 6 0x195c7b9405799da0194317805700ce195c0ef405780ae019e0ce8ce480af045c015806519da110c41f8f9900ae0814759813504463384221883f04260844014824d00ce083401980890e961fd446085fd08a2131c08182b90941019e0338d128447017466d4205888600ac41f820500ba016464d420587b6110c015883f07c20bd402b8919022e01946768f990cae1a841114067841a084c67f820500ce208202bc11700ca33b47cc8443005620fc1f083db00ae01e417a82230cae3e42111c5351a6e1dfc0198684840b33fc68980311982406a08bc19d005600140228057003a351441f8116833b00ac0328211041a0814016802f044618a4638829718fa0c540ce834f05550c560328223040a00b40178c71063618a414b8c7d0a6e0aae3788c8a844708140188cd919da00ac1028033041a084c168855b0205081602f802b00ca33b41068213062a0aac10281ed09ce2e640a08103026a0ae416880890e923cbc6338821193e3ec469e420585560c5402f802b00ca088c102853501121d247978ca31f62355a102c28f049e03141088213041e01dc7a88029026a110402f80890e923cbc3a587f5040a355c6248d371bee192480d862d1e7a11d425d84fb2045088e02f83e107b6083c17b8335025e04d404487490f0a088a19acca3066a345a155c0650ca633b433a831500be00ac31783e1041a0f6c10982ab06fa04d4044874b0e921fd43c286a105be412c1bf82f51e8a13c4081828f098e139c27e901b1bed13f62208d3689e3110402f8ced00560c541be813505720b4467084a1904233621bfc2f319b50df6106821301fa1a5407d42ab8ca619d430d861d05550da633a82aa862b00146768065062a0da403a80770ca619d402f804501121d2479787850d420b7c8258ccb0ff6208a1b4c6530cea0f841ed8f290ca619d47938004862b017c02280890e923cbc3c2800500ca0c541b4807b06fa17f43248c8920920a3c633437d80be02243a48f2f1e7a11d41be854919a50df627e854919250da623586e511e6412a18ac05f008a02243a48785000a01dc111ccf10ace336a0f6c4a71ac9019e26387fc80570034002804b00920134015806500ce07b418a836906fe0a44111805f09e20df40f585f7011612843a48f2f18cd17de69e8c9f027640321bec00d000a01240158cc306fa32443248c6489e334b464e84918c921242250c34703d6205c3c042239a6a32f46828ca11a4e18b409d822286ff019403381ed062a0034002804b009200ac7598291026a33b419986fb19ca32cc66e8cd919e6017c0f5903686d30034002804d0ea90c5603281ed0cb20054676862f0cea0da47a241ed83da019c009801519da0194317837f001a00140268d131a2a122c0158d1d062a192464d8491827631920f6c067001a0014026806519da09bc02e875509220c5447981ed0e921e142b382750ca2352a0f6c00d000a01240158089011607b41be449180260054317837f8cea194c30f83698cea004c00a82ab87aa1694155433580ba09bc09d80890e921e143bf4067801a00140328ced00ce0924024804d1a6e32fc02686e900ba012c0158fc90e961fd48138df680cf01940068ee719b6019c032800d000a012c024804d05220cd21a3c62d200d05ae0b5899102d226a20b5c17102d6262219acd37197e37dc7ff8d288493195c31781df894219c2033c00d1f7e01960418ced00ca019c2428f9703be124424b8d710ab634d4124800d00961992124c44319da0834109883f1732040c689814105720b443238c9f1a06201c018880d0fed077e033806519da12147cb8c5c811f0934025802880cf33ac032808319da083410980670886023c0158033006200bc41f855b03be040c27885f6811f019c0328ced04920cd41a38369066a33b42ad8443107e321c02680490096327c65d8d0300b204ec04481ed0e9640dc775808f1a7d0d1e03280670492110c1a3883f009a35ba1a3c06500ce092419a8ced068e13c43538d56868f344c1a3805d193e04ec1bf808889e318e440a437f91e60dfa19acced0ab6003402b807f00f23d54310813518be02246898faf193d0926033806519da0f8410683db04260cd4124800d00ae01e417a862109ce0a345cc8103026a0ae41688089104213c41bf46218c8a345a124c33500ce0194676824906d30da468b805d0c410da61f083db051a0da417a46218c8e1882322cca302761a14404462199da0f841ed828d11820bd2124c33500ca0d1c479824900b20dfc2a3c13b01110dfe3a487851ef6318219ac06700ca0cd41bf807f027609221bfc443107e012c024807f190e0df41bf85358276328a1bfc13519da08342738101057204ec7fd8c9886fb04ec648433580ca019c221883f0096012403f8ced066a32d465f86a709ce330c33a8c87192201643738821198a0ae4389892c866b0cd43a587f50f8d023e3fb86370572023a1a3c10704910cd60f6800084931a9c2d885ab0b4a16bc77783691aad077e6818cbb0c760b4413683470549019e032806703be00ac0198031005e33b410682130ab6040c1688d03196a18e4627846883bf33b4106821303be092409a80fd173203ec1bf82b905a21f3c2a38df68493077c0628ced041a084c19a805f01121d2c3fa8eeb06fe040c1be82b905a21fdc124853486ff131c310437d80be) (ReplayFast.packedGroup 6 0x3ac26abc6d120ad32d63648cb492d725ac4b7802898fb31f46ab8bd29ab7058c86e4d57860e0c0c5cb4d4d861601c41888b76992301d40e847398bd207341234535863a205221ac739011501c6648820d1a9a01c42128e93067e4372038c3fb1a9a32442e88d570e221a2c34884350ff601c4189895a80e30c7c1eb8253055a34841fd825d05a6083403885350ca63232038c0e100e200a26acc3a510f1353e2f588408f2f194c3cb4c91886a35641898d4f0d161a443418d571d4210d412e83fb12b630a42e080cd06162f4c0158d5b0432058c1ac83d71921356e645876c9ab30c4c5824d579a9e1bec34a8135189d354e3b4842a9aa30c4c6974d4f84ba0fec6a58d4d862610d46974d4b855a0b5263cc51318f135162df8d449a8f16fc1f58d4582d2086a6a1c3dd06860b5269fcf89020a17ac32d8d06886b0fec1da842d076a0fec1eb83d920fa10d21a4c3fb067a0b542d283490e2134861fd82671a4134f61fd86c70d221c2a10cc0cd043134e67368c289a6f0c741c24d3588f241d2699c24300ea39f2698c6df0e2a41d2037c06f03a134be1858bd29a5b1e8c3b34d2b80de075a694c39d152d349e20c8e729a4b058c1ac4d0d884a3432691c4231d25348607982d29a3f068c1b84c498b963122656c5eb084e32b268ec6dd0e553466083826f05f1345e1f583e915ad34560c583569a273acc64a4d118d3e3bfa687c5151b81343634f869d1919342e1ff907c9a133e3c1a74d079082067a682c4250d3e0bdc3318c4c9a0704d4680c5131c2133fe3648c5099e3042c6ce4ced87d60d3a675c1c108f2159229ac3d707ba14d2670c5a10b5a13da66dc253191d335e2cf909c99ab0ac41f142dd83720b72644c0f91911334e21381071fbd1666669846d0b32154a669c46d0a0133460d08f78999f14747b44ccd882608da665c211063e3a4a64ec127193901c614f8071054d33160858c2e9987115488a4cc19cfa02e462f4cbf8bd63a1a0c6c17b031a00a265ec5df1e1d32ee3ee90b099730e941cd8a8a89df171c2774cb7881a0e9425484f0996b0ff47ad4cb39cf208da658c67505a932b614480771fbd32ae15483e2994f0f8c15886a099470f741e983e11905328655881af14a9327e1ee83d306a532760928028993705dc0144c99848605740eb41a59516305c0d28b4c99270c8435d49039206241c30f4c918c963232647c31f005132361fd8e931d4a0c8430f4c8b8fba42c46174c898b9e08b261cc6db1871321e13d812705f1321621286db0dae320e7528ff107c5320618b83dd06de09bc17f4c7f881a10245a64c7d860e0c345bb4c71881631c2496c40d125931ee1158e6500923d6263cc10b1b8131ce15482da98e310245e34c6f86420f8a636c6070c061b7a460c8c106b1319e1f18ea50562187a19ec3fb067931962ef8c6189523c3a62fc2431cfa01d40964c5d809a11a262dc01f03ad13be22a84ee98b3042c629c5df046d314622a853e989f144c71a433d85aa0cf41f14c4d8bd6109c3954c49832208b2623c69f0c3d30e636b861e9733033c8584a158562405a4f4c5dd046d27962068236939f100407c82d8931f1a7480b492d821608da47cc77909b51d561fe875491ef06bc479c5dd046923061ee82da8d0b1994342427180ba09c241fc20d2239208e1f8904e8a5b01742964821891e23e240bc48f1ac5118e31e84628867106421948158842433a13fc09704fd202628e90e8900f177489747fd87de418a3fdc3fb20f113e624c84f884af00ec12b403d807a3ff2105c15b1fcd018e0318f8682ab082c0aa464987e219223ebc03f20351f1e035904a8eff0fe48654765807a3f621b3c06f06cd1d562e5905a848b083c122474187ee08a218dc63b063508161a28204822f18f408b46f98ba243d2255c4ab1eed1ba610684050e221a3c34485b30a46187a372c41b1e061d9439346858bd604147c48e870cb61b7a332c4192209192e212869f04fa3aba324c5c1225919162e0842b0ed244b2314ceed1f2e0b4a310c22b223203fa2fec18f045917de1ff818b0d920d522bbc2791ec5118e23185cf21f90d3e2e0834e8ab710048494535863e0dfa297c0ed218d13f60d18e6089f70f641e782d489e317740d2823489d310747af44db897616f42ce44a19e1217ba23fc1bb083e0e1221bc3dd07a2097416a437f85ee0bec05c906c86fb173c11543758b7617ba1b9c695086d0d3e066821c866b16e42f7431b80960b44136431589b613a42d942ab86ea0f241b942238bbe3b7c119420582b240c20efc05d1ef506763fa8eeb1f39045e0288fee813712ac23f408f807e18b4229406d80de055c0f981d680cf16242c38579187101961088213011d010603a8132805700ac62a8067008233b4049800500ca33a2033c067022e0012033c09b022e001402283db00e20f8403682f5033a019c03985ab0b5e01bc2b08ced041e077c10280971429081666582e11925077e47f804718a5067603985ab0b5e01bc2b089e513d6025c2bb898e80cf045c00280730b5616bc037856119da35d414c800500e601b41ed807107c20bd402288f300ce27944f589e908da14ba08bcced06fa010600680410009019e02283e107aa273c14c82d280cb05145cc4057807e18b4795402b99da00ac02b806700ca1d540f68cb880cf015c2428ced00ca)))) (q (q (q (ReplayFast.packedGroup 6 0xdb213ec20d214d069e03885fb1aa2109413e8e9f21263f940d3842f0e4e1c942e985e70d320c4c6078c2f198a30d420881af04721ddc3a290711a7110be6a88425041a3a7c20082ad07c63efc32581351ae21adc82b8f3721461a7462386911ff9069e210827d034e3a7c13e81351a09069e1fb842e834b069c0d2504b9f7e412a2fdc27d07ee17ea853c5d11a0d340e2088d02a13b1a84781508d883640e227cc1df1e8613e2404c5cb10111df6045877d1e5532861d783b5065132468468c90834f069c65050939abe09f2830c5cb0a75357e213820d080a3a946af4f9981e608960c0822487070e0c8304f7b9f323dec5fd5091801e0034095508d803e006409446b590821ad283ec021025541e614f829d015e19c2836c3bb0efd418e2f390e2a0c3056c82b505b8772098c051829ca0af1adc1944ef388223bca829c3ef20a5347e86e81751a3e4422829c5bf20a5413e2e485389a5f173c0c08d2e9eb706d47ad5039876a42fa644c40119113da60d18f688bfb172c20080f30bf93b5e03d8ed69fe317a47bc4f9f818a3ac27c6c28707153dee21490569cf70f9c19d4db383421e42697c0f5044d347e88c8c9c9a0b39b46274d038eea1e9c61bc319072a347a349d0dd2232066a1b9c40306e509f6697900f1ef634146d986930626100c0388f7f0c960ab45fd8b0512b6255c5ac8ff1181e0c6413e86990d3a3314617908f1f1a30d40b18171186617247858e7a84fb10440388bfb07de0c644ab895b084a428c757810704de423c61a85e71dfe1b3c36a836f04fa3e7c3d246939fb21c4c1898135084a3f646b8869d0d320ab4274810704f2192c582895b16b23fc46818391070e0e2c34980751ea230da681cc2f12b601c45fd8f8d02ce05c454b8c3307663c2c7508d029f1b177c0388bfb07de100c10b87671cee3b0462c907107923e346144db39a5e3dec212900f041e40e482783131b65413e21285eb048634cc156820f1fb206ec886840307c6082c189904ea0af3e641d28a82a09f01c45fd895b1f321a4c6814db380e23dfc212820f20720ab409a8bfb160a256c61783ef08063fc41f183171b661a4c61485c1069e1db43b587dd0f3a42c43418d4b04aa0ce435e86bf0e221724619469388063a84349904b8d66311a6d9c20f055a10941f18c4d21463abc35b812504fa0ca4289801101fa36cc14582d2a07f0c642048f2922460dba682cd2f1ef6403c6828313207d34266848c589ae3008400d8d70a07f01c45fd8b0516b230bc66283ef0806177c1b98c29069e1d9c73b8ec11aca41c460786991fb1341609a80711ef6403c69783131a0940e62018ea49eef100c1f14d059f12083c21282ad12b6255c20183e31a0a406c7bb50378c7a1b32697c313201e34ba813c3ef204d31ce12a8c72a04f3afc79650239d421a5438986d9142a3c2a80ec021003604a280dc68b0d2230e269fc427041e3a9469f870ea01f42047bd427d8d2609f2682cfbf055a34140828f890d3a1adc30f83290d26098400f801101fa0b4a806c39506e134fe3458d3ea00f3adc3fe4ef587de059c77a87fc9ffb3a941f182d51f7e1adc130861e9ff71b747bc4ff38d7214941944f8d87de1a5475082d90d7a03147c64ff1880603140668ea30d2a30a27f7cfef1bad3dfe7f88f7f17f53fc61d08397181d3fbe7b88f669fcf0c941c34fe586262d627efc31317f53f7618c83389fb309e420e8eae9f970c641c991249c8b11b4722427d855a09f4179861f0d1a405a7e4c32707c53efe30d802706513ef60ad82429eef352c385870f04c21acc7bb4fb5882a429a7d8c39f1aa61ff27d7c24d049e0a7a75fc1711d7d3e8e12f80f705ad32ae65587b09f3f1cd41a78c288e7b10ec39e4f7b9ef63a7a7cec687197732ec3b64e8b891e194474543cda19a0f327cdc4850a2930de09a8c369f330e841d18a96998b33145ac48078216201a7bdc72f20ce3dea7c6cebf042d34762108d1c885f0ebc2174f8782e21afc19d4f839e5a2eb279ec6bd1e793dfe1cd8bee8e73107c39c4f7b86220c2c5bb443187f210c27bbc5c90d993dce13c8ea69adb09e427482f907ba35b239ec06b0e7a1f1a7b0cf6109d13da620887a31cee0db4118826f020e0bd27b0c3dd0aed3d7e1d0842a9eb70c8c2bb42ef8a42147c19442b785de0ada7aac1051f12399c4884f478d9e42427a2c16502da1cfa7a0c32307c53cf612a83389e7735dc2d68f129e63095416b4f2d87de16fc0b8821a9e53102421548f7882223da793c1a11ef230ca77ac76b0f3a0cda779c1af0bba0dc484682349ddf105c2174ebf9d6e0cea75dc20507c5321638a8841190930de2898daa80e330dc03843b7876e1dfa623c69d188d01c60388e9e9ce300340cb4d4d86aa013c1a9407785f60bdc03b8f509a530ffc36485c90e2132e665c8eba986f0ed46a64aaf955e16242c18c36955f2abc2c08a9c997332e46944d4d9a9a10947384ebb9972303a74fc3130c2b0c445cb41a7834e068c5b4460d8c2a183436f4d9d8a3a35de22a8ec88cc7438c39285e70cc61b7a6b6c7131ad935d6128824f05ed35ce2f3872a9ae304ac88f4d6f84fa0be26b6c2ed070d35ae28e85c708aa14e2370c6e106dd359e1ee82fa9acb104462c4d638b8e3bca15bc0bf056d35862c18c429abf174410690b51a7e19d40824d5d9982) (ReplayFast.packedGroup 6 0x42dc491854312660fbc10a81691ab6260c1dd83af10f2250418c840f06761e643d18d57130e1cbc2f3909c9ab7009c00a8f229307110422386bd0d7e42a44c149658e5e3c720b4c16312ca356c45d816922fa21e247cc5df0412146447c84f0a2fb059c8b88932a2f7173c077822ca2f303b474e50618d2e42d23eac441088e41821d4c3a90fa945de308861b22eb1b7c8b9c427220945c622084470d9242a62e485409de70c641cb86d11de5403e80788489d731114220869501e23ae24b2c1631f36260c4b2893302e2437445d496587722592819c5e9215125962f8896502c6397a7cdc441088e394e2e4853a9c9f08342e8884082d3260c0b488789b1b41c4760876691ff42544ad85c90afa253a286c50d0ce1206e797881a8be7167c39345f1890a18443048671088217cc6c6844311fe17c47274d8d9b1a16142c488789b1b36340548e529cab10648194e539f3617ca727c4411c9e121c2468e529c9f110c2208e4f092639528b7c2c300ad35b62108d6c9b1b11042218d8d22de123c24c84951c95413e2f385b29b27139c7584d918882111c8274d8d8c12184424284431b1a121c6c94d8d8c12184424284410886363424686711b21364e24986711b25433e2ec8411219d459e2118e7c8be7110c8b791668be3111422385f10be616ca8b7c4850c221824338516d9cee3c348b5c5eb11c925d612e82d691af110c22388d712ea161c8b55055819a41528b5d0a910d545a64248071126525fe2b8897e8efb189c3be4d558cea19e417d41e58c06355202dc05b03c904663c28f2f023209da3adc05f00621d6a0f2c03103ca022a4d7c6c9135d197e313865ea2cf38b42468e24a02b04f402e901480db0d742a2806ca2c7017c01781eb01151cf6125873ca053013c814516189121d925f4cbe9180a0e5c5f84f759eea3d22406c65100c6203402b465f85863caa329c6530cbe0a82865c41d219534ee0859092994f0e6c794445380661894229477d85861df23c4c3fb1d26329a3abc0631a761d5c3c44fc1805a3f028afc03101113d263288f48a0df16b42d185389ce3171c29c4d73803239c2642c3f90e151cc61fc8730935f0c741d6906e934f108c2f58fe1048606cc64e49a58b7626bc4d285bb22c226b42db89b30d9226a41d083e70d8a1b046b984270bd6083c415882d0b6a458c794842b1356102c4d38c47020a1cac8af86ff1909458e2dd89b11ae6109c2f585b71366162c2c687bb1d8215c42c389b51312147478a9163215135ce2dd9161135a16dc4d9882b105a268c20689b122ce45a436086c90d8a26a41f383a108561eec73b8f0d0ae2269c4da8425188e35ca8b4c5bb135e269675089a522c20c3c4d651678b7626c48b089ad22ce100c8b251678b7645844d685b7136626bc2da915d22ce3a848b251678b7645844d689a3081a16dc4d9882b105a26bc36086c913520f9c1d0842b0f7639dc7868571134e26d462385e70db2438c30f86fb131d45862dd85b7136620ac41689af0b6a0fe48ae872f21a21c3436091610dc9459618789a4a2c7041c2358500a2bf0f744d7901707a216d42db89b322ba20ac41691630d6e457c30f50178d12405a8afc6d922bd458e77f91618bce457e2b889b4a2bb1a3c3628710a2b70f9c7af5069822a41a28acc72f1e21455e1f7821a8433170410c4cff831633fa874c5cb21d1208601888209a0b10446824f5b87663d6a4c7c2b5131d10ce1fa8432a2370fbc88d515587c200ac34183d505b102de03580b68dd31744374437f9aea0dfa1bdc1b306f50da63078368a29f0fac8a74fc984223f228a9c3f1043945463248b84a29f354c10e500182ee4002278c40d09e133360848ccca19f433c2f7514d8bb243fa8a5c8030bdd317629e853b0d96013423244ed89da31728a4c5ad0b4614f28a3c3ff0e21451600f801101fd450e1908f52a27f093489f4fdb8ba21c4205fc0bf07c531261fe8c48932f16144cb45218a423f6a4cbc587132d26be2dd85b9135d19161f88644a2830fac10e513f84a20b52800c525200144f62c2889e95bf161456f4c7b8ba231ea89dd13b152615cc618513b8afe15ac54a4b078b7616e42db8b069a870fec6a149698b7216dc4b4513987fe443c3884cdb87fa336c1aa8353049a06324e2c9c513714476126911c938b268c32489c4a26f033455951358bb21d1c119426384c60152899d13110660c044175131861a0c1c473512f8b0a307a075c0eb005144b618e912588420e127edc31f1fb5400618f9000a24707540b0511f8ae22c0a561c57115851f2e3e5852c98cf0fec6334c9b8092326a88ec24f053943f639a8648a0bf0fec82f4c5d8c7231727f3c4210dae3f9a87ac18700a9430e2c390c2a19f1dc411a50cd819e032c55e50cb98721caa861c5710afa2ab27f4c31d1fd142fe2b8857d186142a60de8560a14f0ff41068c8f9d4a323c1f14e0780e6053a172c2e505c2381a509c57d0b0a284a528c5870afa294241ac25d10690df6077837ca127176420690278bde1dc411b4ffd8b0a2d3a7f2c40906dd3efe2c38e9e9f1f12a411b4f378b0a15f460e4e9f8afa2a4a62dc01718b5354630d86110dbd34e67c788f68463104c10482309a0b17740d78238998b186c30486cc8bf71be485490b4885f1724785870c85cf1afc81342319cee1e8c3d8823105ce)) (q (ReplayFast.packedGroup 6 0x1104223896921d221221edc3a112590ea63e2808787d6329a011c8e5002900761d4909502d200742f38608803b0ea484a8169002a00744818608803b0ea449c8023212a05a400e882d0a1224cc04386110886186c47f88bb1082233c1ed8cfb219e1cac2be81a11a62253a416c023003a00540558443088212c2304c57112a9009e091910880470ea42f88942803b009c1d4883d002a00740118609129e23944678e4f0b3e3a344a4812b1256331408586bf1b8d18268598014804f0ea444c909502d216ec47f88bb119e17642be85ef129e200c6c88f9b0e6a1b240b19157125500563048015004e161c42740278f1e20d200ac21510de009c00a8f9b1b221b240ca482987ce0e7c21548178bd2206a403c5e30e45182684a816887531cbc7ab83a88aff17ac46842e99c1638ec1748dc887eb0fd475543a98c1215fc1d4882d110615fc433816920da182440b889f10020ea473b857f0c1220b4043872f11a204142f3887d1152201c45a43a990ce05a483686090afe205c2dd889f10061cd488d83a9106e20c41f8821b1a8a058c8b888448753219c0b4906d0c1215fc40b85bb113e200c39a911b21f223b439783a910e5205e42b884f1052440c435457f8afe219c0b4906d102e16ec44f88030e6a235c42b911b12ca23b246bc86702d2205c2dd857f113e200c39a83f10436058c7cd489f90ce05a446b85ee902f15fc30488170be2227a468c72f1e05205e48a8c450b92205a2bfc8d120da219c2bf816891a324540438c4511a1185e1f88d448aff17c42bf46098c2e18242e8896b12df174440b8d93122925ae34b88168417082c1f1488390ce05a42dd8311110525862be897e91cb021c62685eb11c9257e1fc8eaa90e7021c20d872910e61c9620d8724922b1cbc71a48d18e5e43442cf8f0290cf021c782457f92be15fc433482382461ce21d4c3f30751206e0919166902f1cbc868478f8bce393a3bece6d0a251c7e65083e28dcf2454015452b8e5e0dca238c0cd1b550bce3438822810f1844304808705e619c4373877d212a05a42f885e70ae22582179c52b010e0bcc221871f0f1e17344208ce519f61c4c238478f8a1200743c78eb30ef91e3e3be8c950276315238fc52b010e0bcc2848443003a008c2f587190e3e04ac7158d8908e204ec6e5452b8a56021a3bec5cd10811b9e67d87131e4114ae057909502d2110c22388350bce157c437878f0b8e22ea179c6170c223d343734087a12a185c30886a105be1b9c289813502d217c42218441088e25ac04382f30e32157c41a81dd08e238746c08ce500660004420874b0fea14ac37e8e2688e342540b4844708860bcc38c855f106a07742f884410efa00042388749103638823bec4470886157c84a816918aa21042be85c912fd11c638c85f100be00cc04488170e9633dc3fa88410a561bf471f42f3888611047218d891c4638ac0198816810f425430886170d420b7c373896b0a26256c389871f0f1e07740438d5104f2110c2208d891c4638ac70680331d15021e84a86170c221a8416f86e70a26143c4b58d690e26256c38f878f20a2077446b84430882151404382f31b12388c7158e0d006612f2043c95b026a051c0628447088615840d08545212a05a449985f1088217bc6c48cfb1c4638ac400880300be00cc04384bd108239dc3db87491c1a23fc797828f1cc211c46ff88d10efa44423c7d09502d2110c013801d088e1e3c41a496ba12a144c0b48443004e0074223896b028620d47f085e70abe1e3e2b086dd03a11b9e30886090f1e19c47168e350dce1c4c719478f8886389484a81690be2110425884af015e20d414985451c0a1944035878e91af42540b485d30bae17642ea88d692d7144c055850e92b7048c7f0494189e239e447d44899c3e38942448e2c926716d4424820d108122be2dd85b7115d24b6784842a924743f4401490781aa36c2481c5e70886111c0e18c6291cb3a1c8bb48bb841e353a437c5870afa21ba451c6990a0921ce2f38d50909316ec2dc88a2906b161c2b88872888b0df4839906082d305a445d844512b61cbc0d390b511ca2122222c1691176111430b86110c12186c1f383e9106a45a2472c6170c123af483986968e2b03148584445888a05a445d87151d7a185c30490730d2e21e639790b48e2b256c38a8879126503be0778c4890f305a445d8e4f0ba23a3443c85e7130e32dc8b54715888a05a445d86170c22182430d8715106b41cc481471592b60e846ad87bb088a05a445d86170c120ae47278715216a437c34b47158ba639dc4ad85eb0e32179c38a897b11ca261c8b6840d046a08dc77989230342041c7b98940888b45a4222900f12b60e846ad444590921eec73b8445201e256a222c1691176393c2e985eb11ca24b44bd416982d2185c3088609088a186c220898312b60fac483883522d221241d08d5b0f7a1cd410d8217069e16d406280cb12de13dc34a8902906b260c4ad83eb02d2185c3088609004e007400a861b00460c241878923120602a475c896b0b82086c39a87bd194e356c4a083a104f220d449949079306256c1f58169088a11046ac8d5b0f7a1cd410d82170b6a1704062896f09ee1a5418789069ab7185c30886090c362074653842b11f6248c4a0840711ca0c4c18788491206048c13c8f349307184430b877f0722) (ReplayFast.packedGroup 6 0x367c19781ef06a2070c72f8203071a36a47c587870f163bac3d78257061a0e9a1a8c6c910b10d36293834d0a6e3d9c6d381f3007e18b46bc84950f963e4a110c20d04a2094c20283e2819304a402281350026094400d8253049a00846d68cf31c2e37ec07d80c9115e0ebc1f182211bb60cbc1a888ea875f093c704841f083a40746e3913305c2242a094c1350026008402283ab075e0ecc09480fb041a1014139c4211d4904a67588013004a06546cf827306a204a4186886086a30c34493412982ce04a2139c8eb10aa059c43f40c9841a3112022c2730192032c0628421008a3a941a8888507ee0c34485435186060322196c109054704344694273883a032406580c5026a004c00d8025049a00141518d711d4a17ac7438eb107fe1c0c38381951c822222064c0c9075e0c4c47840c981920c2c47340c9849a03246f98037049e380466e86130c161874129835d05be10742bb884f070e09cc3c38eeb04b23cac70a862b0e0e385a139cf8b04e6383c323813d1f76384c2528d7e8193184c305861d04a609341c880c9065a0d4420e843111e20e8447583ff109e0d4c37d8cfa86a303241c8824f04a60d4445f820f221a107c23f838710aa0e94478889b0c26094430e83f30dbd0d4606488e7021204d4117901d192a44c4478841507f23a92196c391049e094c1968421070d0cb61c8824f065a09341a880af05390d460648391049e0cb41a889010c26006c47a84810b32380c23688fc8b330e44064832d049e094c23f88bf0b32042c47e45998722094c064835d049e0cb423f801b0c260d442408c390aee068447a88bf1202177436782330eee1dd43a287f30b3223f261cc8bf026a0934473901d0212370c6df8db91a363e2a1a8c25310290cb6064885507220314009802504a609341968415074623ac1f9903906a20d4c37e822b1a52065a44dc3a311d50cb642a83a511e10a8e16282c11bf10326064839105460cb406581350036226c6898ea4865b032c196825104a60f8c44dc3ff080a0fe44448c39073e2252196c20f041a21ec08588a48547031409a824f0026006c126841f083a407414e8faf1e3e12b405840c98722093c7cf80c9225a094c12682a306a207cc88e42a381960fcc094c30d112903267cf80cb019202bc44d8129038615d445841298722093c129912481930e441278253224a03247cf80cb111204a4127839107da094c23f887b0342070c45885dd05460b1c15e832d188e36146c186fb1b11311e43d8135026e08cc3b9887b0412311c64b8c951b8e370c39d84070e0e3a92623c01b20f90a8e09a801b049a00846234129849a093c1c882a304a611fc0ee8135003600841988df11afa04dc6dc8df70252404c16f8e8b1be9311e6be8137025636e2622c41507ee3a9261cc84b019621524e7c3192019269e4228efa930f1b6439149838146097c14e497f90d63f824bdc6c9200525ae13c880e92d30bec42082f48e6310643984965835e0e5c36884111d1112a6254823492c31a544e749559b1a0d3a1ddc3bb1ddd253e15a9016847f108c091823e929339e47864417882e39ca4a1c19f0e4d24ee29281c70ac524e636c86d50c3d24ce0628e9c80cb0ab476582f51d460194169492d8d0634a2495c53d195e14e2481ce771cc11c8e2f3872291ff39dc78648ed8bc6170c393819f0e5123a68348f0c91cb354c6a242cf80620174474827685970b2c16783e28fa3029404c802881b30b1406c40498172012400a45e59cfa0f3c11545478b8617942028e650fa2446477e8243017200520cfc65b0e1e19d40cf405980b2151a46fc6750cba187a46dc42702b9235e0a08f588dbf3fa436f48cf809a13b4234863d0e21232633b80bd0989005600a8e7e9177005486548b5802a269a457c01519b522a600a8c66913f005489c4899802a323a449c015214d10be00a842e911b005464d418d802a0632441c015203521f600a902285bb005416e4873802a347a437c015188d21ae00a8c9c90cf00546864857802a3232427c0151905212600a8ca2908b005461c437f802a0dfa420c0151d09156e00a855a8dd3005437446e5802a1b921b4c01506d120f600a9116906f00547664835802a443a418c0151d9d20b600a90a08fbf00547a747d5802a3c2a3c7c0150fbd067e00a819e8c3f005430f4029802a00a20cec0731fa9010e0ab81f30086067230dc7c507263ca2308c05d22bd18261f585bb229a08722f8c39f1281111e00a82d905aa02e47704023855a13a420e83e30aee00ac03a868300460b52221c3dd07a60d42075c01501be03aa220c01501ce3c1a0b4c4ed206e1c42032c0150c763a12011c01500ca001200ec0151fce311a00ad09502d20054011801d0886111c22085710afa237c46d89030bce23242b0839b0b923e6c42081f519b9110684a8169002a11044b086090be206143ea4609a12a05a422089610bb200742dd8f9b02c643fc73145f1a12a05a42b888b4888342540b485d9002a007422184471206179c2b081a11cc239dc3dd88010c121e3c2f885ef088233fc45745f18be242540b4801d1276021c89e4609a12a05a400e84470886179c2b081a11cc21dd43d3855f0d9e005448186111c9e1822308d09502d2007422384430bce15840d08e611cee20042ec83748c13007444687911125110684a8169002a))) (q (q (ReplayFast.packedGroup 6 0xfc8128e210c5a018c3a4877b0f92016479587d71b920ae426388f480c71944035878504ea018c16f8dc9028202e40978ed900ea3df201fc06b1c6e188c04580891b0e215401f8e32811338dc04586a719ea33e47198089205e1dec3c086a90f0a3cbc3e68e391f023d2c7a480470bb6388444384c9011d022e2468e36811338dc246803f9b5e188c328806b19ea33e401f8d87006201b43c28c6903be372416f8141017204b403a8deb023202dc045406d8062188c3a4877b01120c44795403f8c4601b43bd87c90d5238e472180471c4200fc047825b0d7e04fe37d8e3e80db1e1409f8f811b9100de3288145028636bc6e482c1006e018c3ab880d0f0e131c7108eeb09561fdc71b404380863ffc6ee40438ca201ac02187870fa609dc0368f48819338a414d8deb0c5a33d467c8e190ff21d8c1b087871eea1fd4775854d0a9e023c3eb916f20120322308c6111e86232247ac8d70282446408046f38de6386226cc0bd09b23c02451c107114513ae10685e70a3a13ac4044011880a3f6a006c011001a075a0f0c15306ca07840d848ef842220b48aa48ed855a13a2475c41d055a0bd4142840311d620b41088f4091d7100c20e82ad22aa019677c806491a7179c46941e387d61eec3de8e770e6a39840f1821a911f0f9c44748db8bd6236a2f8c3e70be1239e1078d2291cb01747e048d383863fea464c05d0acd23162f4893a8a8f08842a348c387fe26ba458c1f5205122be2e6915c90930f6442448a589be2322346c68d1429128e2518fd2913734cc64c489387ae3202129c253209521f643e8372911f0e4c81f4663884a198a442c3e71f9521661ce8d5690ab00dc824484f882230da425c4031a7d0da630e83689067179c77f894f127120be2f389390e4d14362f3844587f2106c1d7c72f128623421d3c18519110e3647f8800870f1cb447642e588061a5483542578b6220ea00dc01b03a309441298403227e1a0c015813107c504ce309860b0a19006e309860b00363ebc7db838c80370b9400288f104a2006c47783ab008a0ebc417813309d20cb408388bf11fa103447d85df196504ce00283508037111442a8005049e006c012802106ba0ef412b88e7070e22fc0e881a31bc20b840998db6870f0ffc1d3425790aa0b9400288f10812004c128801b004210941c38893065a095c45f8c6511f91fce2ef84a8888b0014478824f04a20ecc1dc88ef075e102465387bb1cee11141a8832d117e109417a810718a623f2222c005070d0b9600288f107220e6c17288ef10aa01140e9882e85cb0e9400288f084af0fa41f5887e8263109c3f98445080e0f3c3d780fd049e094400d824d0042109438d8133109e0b941a8883304ae41cc1698913109604c2427c407079e1ebc07e824f04a209346e28dbb06a20b8c12b907305a620cc4428913109703143a347f3888a101c3d7824f084a1cb438d83511216095c17287f290670e4424047f39196255c4a285d9046e1dc419a4445884e03f43d784810722093c70683cf088a101c30c861304a2006c1268021084a1a841a881331c7a0dcc169813105c6244c062890b0e8f17048a744818c26182c7d784812239111607e86190c16111207ec74701fa1ebe1fc841b0e5e33ec75247478442106c2d8883b0442109418488328b630c4c83f8747044210942d8478b87260c6473d4747a0fe04d407e47079cd2234a373c5d90e8e0a8a2e7c8e11e1a25da2d8c30b121514de1f7834e81fb004c0108537070e095c07e4599926a103c485453784a2093429b838708060b4a29bc251049a0fe416980048263221443d8131114913be1f585c1043512961d5896a890302b4338447f858a11fa1f9c40908160fcc196890888ff0b0c6d043a7841e0e9a236c84b10f6223c45883b91de62222218c3eb11c910b62ec841f8b761056250842a87e7103420488c4865b093c128842306590ebe1f383e911d50e9e2138ea4871b447400288f5015a0e1a113c5d1044d0e1e1c38313061e20ba1c3c83b062223c21a8c35111ce0c3c4854351860a0c2447842a38bb23332002c41b07f200141da842c800b088400980210036094412983f907c6001408185a500561a0c38882a30b62184c305861d0d9a0d44741850909dd0d46128825307f21b9c1f1434d80560b0c66c432f85863752196c12305e90a8e009801b0042083407d800484af1a54201913e83a702a488e41298812102c48440c98b7a12ec81040b187de3ec2022c253049a04a406486bd008a0ffc1a94045808a0c444754045865e032435e8129008a04d40098025049a008419580b1015e0cb407d80ff0b9e074c11083cf04ae066c22a905c83a704d40098021049a011409480c9065a03ec19780b1015e006c01282a303a6107c11042a3826a04a4064824d049e094c1c28f63083e0a8a196cda106623692058c32f025204d412780130036094c01080b108fe04ac0948253049e032419781350026006c058847f065a107412882f4865b093409a901d069a0cb41a888c2854740741a682a302120d4608589168547093409480c9026a093c1298f63203a0d3415188c2869b36f41988db8865f04a488e40c98842032212bc013004203ec7e380fe8193011409a80130042032411080fb18ea094430e860b06ba04a4129824f070e0e141f18fcd1b4a368c1268da1069a) (ReplayFast.packedGroup 6 0x1ec42f38c7719de16cc26f810280a7074c12b404580860014309860b049e093483c81dd00260934010839107660ee4022887b116e222423685b103a217641f3882b10fe10ac054834d0f7639dc11b857d020e22ac0a781470bce14742e48e97020501161c8804511c20fac127825108561eec73b85cf12ee247c2ef8237020e4222022c39107d610ac3e187b90b7610b438340438c26182c127824d20f20ecc1dc80fd0bd6109c19686190c26187424086a1077a45d4395400583a20114002840907e60c4c41c4005800a014c49a84110086232a029c1290b310116002824d00a623c41a68273004b0014022883b112a23c40098025049a12041d983ab10c2249c0ca8167065e377c3818dd880a71034029830f117d014e002804306a1006e187801a808f0ff41be404392b603f201fc3fb1fd100f62118f76806f09846a540358b9a1c42019c6f70da500c60a980610e65002e03080b5001500be0628146805b00b471b8e430dda38fc37d803e805b00b46c3802f006a382a016c02f1c1600c4035802f1c1600b47108033007a00dc3c6874d0a5900f601684951c4100de0178e0b005a388401987cb006e38a401e8deb00fa3b9c719403d806e38a40178e0b005a38840198e33202609c46e44037805e382c0168e21006600dc3ec874f0a5900ee03a809b192100de0178e0b1f160d7c1ae87c705be1fe46f5803b1bfa3d247a58545006e38e47f582e9189a3ee201bc05d005a3884019824b0c4a114c22880370e9614b201bc5db1bd609340168e21087233d467c844d007a377401b804f0e6e02cc08880151b9100ee01780b8806f146c0aa84da805f00b471082931b0e12540178ddd005a38841478dfd0c5a0a4c6c382911c32093c01b8e2900be21546d780430e963bac01d8e32808700b4710803300b2016c064403b805a38841478dfd0c5a0a4c6c380371c52017c42a8daf0066197c02b8e390572139c7d988f51c7612446e44037805a38841498d8700660a4470c828f1bfa00dc3a58eeb0cbe40640368e38806f00b471082931b0e00cc02c808a805f00b471082931b0e00cc1488e19051e37f40f583470f021d3415f8dc900c6122c8b1402d805a361c0178e37006e0a4c7054037805e38dc0168d87006b0a64018c0371bf900be01680471b0d00b601a8e37007637ac0168e2900fa3b92016c02f006a38dc0188dfd052e386467b8051007637ac1478e0b02ae07c4126848f00d2372403a8049002a36bc060802d207a12f43a485450f0a3e2c1ae81db047a14cc021805280d300c46fe80351c6e0a3c705848f052e38640f88c690276411c3c6403b806a38dc0188dfd052e386401d8e2903b20a3c705403b805e00d471b80311bfa0a5c70c849d1d021bc471f4031806a38dc0188e29203e02e2018c0311c1600bc01a8e370522386401d8e3f00863a02018c02f006a38dc2478069006218cc0288cf7014e19446f58e33204a129c0f684d51b5e119c71c85330c4e096416383630ef60b3c3ad81dd0f0a0d7409a81370f8e372416f823d192101a601780351c6e18cc02884650087129c719403b8c5600c44108331206900d6017808f1c6602fc242802f09ca138c6d78e39006a37f41b181dd03ce02246f54035807602fc242802f0c8e00d4041874b0e923bac797804308aa38cc24d84e509c638a46d78e3900d209646f588b11bf902260ab805108aa139427088251e35020e05f848511ca36bc05b8043811e00ba01ac6670106010c6d782a5017e12140448e2900be410401a8dfc8087022402140c99bd601246e440439c32020c05f8667005e12d427281170085023e08b808e8113022405fc02f1d02023a05cc0371c1502de2728e32813704b411d80be811f1bb471f402f805e38dc01f802f1c6e1bb4036c13f1c85011e01f80471c6500fe3548e388077382c01ac28b0de500be6ee803f1b9200d4714809b1b0e00bc80f8e0b006e37f4772807d1bd609c40354035807e37246ee8e33204a129c6d7803500da382c0478eed007637f2047c06d1c1640946d780b50272131c2718e3901b21d643c0828f04b237f2036d0251b5e129c32880371bfa315c7768e39098e0b143ab406b852e386201fcddd00d637f41478e0b05320a5c6c38e19005e38cc0f890251b5e04f4227803e80d7377401b8e0b1c6640948098daf1c5200ee160803b0526361c09e805f052238640f8847280c701b471440438dde38fa01bc0371c52010c6c380731c66128c71d8ee70d4e38da021c06b1c6e018c7108031006e38a4021808b9b9201b68098e3280d7018c71080371c521aa403586a71c720b7c1468e3a80c7017401b8e2900c638dc03685671f0238ec6e4903b0113126c719406d80621e1c3c28eeb00da40bc32f84851b5e3e5c71c4063806e3e54714404385c2010c32f8e3900d638dc0318e3280d7017424b81df0f0a01b2031c037049238a2021c7810e9a125402c403f995238ea01bc037007e123c6c3403f806e00fc2438e20807f38cc01f8633006e12140358047204a38e46d782590ef61e142b38f251c7500de01f865100d609540318d871c6600dc25680431c42011c8128e3905ae36bc23f825913aa1dec3c2830b04e9010e01f80631b0e11ac064804305363862031c03f0ca201ac0188e3300c636bc42a813d202a189c30882df1c723fac71d40638062)) (q (ReplayFast.packedGroup 6 0x248443b8107084a25ec8518931120a223c322826f12da0bfc09983d3115d070e0128d6a8323003c21c843f02e214c20b4c16707463a62007d0950476003c4c0856d130a22e42e8813d12b2160c43b82bb12620f9c35f917311c610341a88439087e3ac486e816302ea05a421587bd0f361fb43c58e7b0a6224fc18b82dd0842070c1c780f500fe15920b4d0950476003c4c0858310ee22e486e817522323ac42b689850ba20aec202858112c6083421c843b0daa05a470e84790aaa02f4009400fa12a08ec45c800f130a15e41d7400fa12a08ec45c90b3047642542f388b9041a172c28e85b3001e238c0c886dd21f625e40d085df03962564206835109520f9c17489308397425411d88b90b9604f20c8d095047622e42e5813d0476425445c90dd212a08ec43b800f11c624fc1ce81a30b12258c2f388b9041a172c28e85b3087210ec0c883bd0396014c23c8e0e8397179c00b84c31daa3de46f6845b0231003e11d909510ee16244b185e7117208342e5851d0b6611340e5800f01820e1a226c5e71e310ebe85988768577425411d88b9075e0aea1b0c5091e750b1e7868978847708ec22685b7115a16e445085b506c216142b8889d1166330c67f8d6b02c6222c35e8451112e0b1c1d088d311223ca474d878a88a308ec2268571116616d409e444d8476113445341898a3a11546bb84b1031205e423c801301b21304789444f858a0fca226c361047639a440587c50afa15c445688b30b92234c09e897b1122225c445844587ce329a1b0c23b0b0e2132125c4e5022d08ee11d836107e60d8c8b98419049615f44b8424b8ba204f411d8eb121ba0d8c1fe81750afa16144ae824b08f203ac421436187e6101484a843908761114226805106fa14547244051880a01442318361044d113621c843b089d111621d8439089a1114227c1171c3911362f385250ac206dc1b144458bce0d8c22684470ac215942d68444888f07042234445841a179c2e885b30a4610e421d86d90ab2017c222844f09ca3872227c22703061b34347863d19c1113604c844781ea3ac2222c4b108ae1b340c1912881eb038c07a801288831c4c08843478c6218bc008423ba16608ea0e5c5cb0396016c02982508477161c3aa85cb041a216c86e8eb10b0a15c443288710a3a179c09e823b0b66218c42880bd068e0f9c2ec840d00a612a423c81a120e90d8e2c38362885f21442b988dc883315f446c43fd8afa25321f9c5710afa25f21d7c1832002431c07581c1012207ea11dc5e90a3a05f40c78387107e016c009847904750e1e2f4851d0b96083412085e51f86016a1b1c57d10d901460288e81213600421b0c4ed00210d7e3f9897886a342541c8839b07420e9449f89310a6a21da1a6c30f12090d1e1d083a510b50cc62758fa6865f016c7f8432d8bd2395420c8eb121ba012412142e98ba2147436481910a790b862eb8500837f06d40df80ea85bb425416e89810b7a25b216ec5b70b72259a167c11f0236004a0e4c11f03910b1e1f383e9111609c444042c58b9204fa161c5eb02850afe1608336822f10142e888cf044e014408b84690c72004215dc071108d0a6e0d08f7c85333df475890dd00923f8212cc41304b10a4e3f0876f0c910a3625f801a84fb021c42e42778bf21cb486d427580b2004c230853a84e703c434a897484e31b24750424b881a092a12dc5610cc23db2125c10b049506c63b081b084b3045412542578d160462081c4250205094622e9114839b073436e8ff0849f0c741d68814849b10e421e8ced0b824152125c43b087a177c76f82368493082421f843d0b3a1de411a4247815607ea11ec0ab03fd08ee2f49074833b19840ce422b884a0f441e9838f04431c4c17f40c980da03220f8c06b048d07b62c38a9083d71ff469689ce83cf10f421f875e83bf107487341d987ce059c6a9821683a70e6c1ce839714f907460ba80ea833f101463d414388360fe42e68142832b1004115418d884a3aba0abd07321be079485a41558c6e19dc00d4001800223aa0a2c00111dd050e00083ae827f0004222413d8002143209bc001105d04ce00088328093000402441318002269a096c0010fa104a600088de8233000449c41118002067a081c001070d03f6000897e81f7000422340eb8002110206cc00101d50076000801c802b000400a40c9800222ea05fc001116902e6000889e816f000435a40b5800210ba059c0011119029e000818c8137000413e408f8002220a045c00110f9022600082dc81070004439406d800221ba035c00110d501a6000884480c70004683405f80021ba202ec0010dc9016e000883c80b3000441b4057800220d2029c00110610116000882c808700042ad402980021ffa012c0010fa90086000878e8037000430f4013800200a2002c8190e1900060008131044100063d7801b0002095c12681d111e20d3424081311d4a0ffc01283bc8003000400280fd049e093405482a102660542002c1d10026008408180fb0a1617e2000c04303ba011444a88cb00a60e441d983b9126a249c18c8ef305ce25444a5851d0b62172441d80a9049a093c0e888f10b6222544ab85bb000a015c6ff8df11afa01742c280010e9204c418283510f0a35d413a87130c9e00b202bc24d11e20d3418c889507de081c009802105820aec161821d0ece) (ReplayFast.packedGroup 6 0x78402e85d9001e16ec103843f087a00b4375842b0f761ef43d98735043600b40f381e10456151402e85d9001e16ec019841483c3017439783fc8067001c2ff836503c2193401941e780ba176400785bb040e33f40f3914a849b0d8c02e422b80ba0fcc115805d0b0e15c4438422b80ba176400785bb045609344a983eb081a10541cd83a1127a230c497424d8ae20172115c05d0ae201742ec800f0b76081c21f843d0e5e25cc67e90670b3a246c3bc8f0c839744141b1413f8b92009438440799d8e120c03c8faa80bb425409f898100ba15b44c2413fa12a072c471813f127e17ac84a805d130a3a1c155413fa12a172409f86bd05762564126829b12f1072e84a85c9027e1af415d8959049a01744c2800f081a072c11d893e8397425402e89850af221dc0e588c31261072e84a8979212a172409f86bd05762564126800f07de072c0d08421081a01744c285dd08561eec3de8e770e6a3c3462c82371242211c0838001120a19244b682dd04f208ac38888af0d1201a4753838f064a01b216ec5c90e1a1c241e8868f0d1201a40988f5300d9072e84a805d130a10340e542bb87f2432209fd0950b9201744c289790bb60aec4ac83f9027e1cbc2f58f1d11c624c416e893f0ea20aaa16ec43f08761b440d787ab12c90aee84a8979049a0aec49f829b8812425402e89850da2003c11d88e305ba0a6c3dd42dd801e0b1e1f58f288537425402e89850bb610fc21d87f10536154a15dd095049a003c1f5805d130a25e42ed82bb10ee15d44b18cbf11c6103425488fb0a961eec3df8e770e86316478686f5108e248433380ab22550aee84a805d0af22612155c57910ed093684a83a107360e94498893f118621da11dc3eb035e072e2ee84a88323108436b872a80bb425400785e700ba072c397895906a20fac0c88c4d1dfe238c490881d0f7639dc1634191a12a003c11d86bd049a1b143638190849b08ec12682ab001e42540e5872f12b20fac1a8805d0bce01b400d89210cba25e4205881d0f7639dc78688e30576260428e855e8577003c84a843110ee06f42b2424d8d7a425400786c10d8606464c089310b7e06443f7876f1e5908ee007909503961cbc4ac83eb06a201741af824d0476148c22886bb12620c9449f844d13020e1c794424da12a0e74471835f03961c6c397895906a2003c16e8921069a00d415d896d0812093449f8823108d0d3684a869106990b7684a840b05761a4416e423ba12a0e74471835f03961c6c007872f12b20fac1a8806d1242102c40e838704750e761af800f212a072c397895907d60d4420688fb0f7a1cd41c389810b7e3cb48a78931018a0e72228c52319250e7684a830f0612241475a8920870f1ef43db909503961cbc4ac800f087210f42e487110d060c3c4828ea112da1704266435fa12a072c397895908060d32155c1cb0e36003c84a872f12b20fac1a885e70cea1a744bc8921081620743dd87bd1cee1fb478688e3041e0aac15d870507fe4484498851d130216fc35f81908577003c84a87110b9208ea155d095001e072c397895912f21a7449083eb06a220743dd8e771e1a238c107840b0e36179c37e91210a3a08ee4c08431220a21da0e5d09500ba179c393841b12b21094184892080c71ca419983cf00c616cc33b870e80bb425436e893f0d9e08ec0d0805d1262179c2268981058a25643c887a70f7e021c007405d847615642f3909507fe017415589810b9234a42209127039604644718677041e16ca02ed09507fe1b5436c85e7001e0fac1f88959120a04f420d872f0b4a34f402e88a91a861c2a155c2ab0476068484a86dd127e179c00782bb11a225641a8840906be238c0de843110ed0d7e204909506bd0aee3f5823b212a10ec21e869912f2160c27f88770bbe0aea155d09507fe08ec0d086dd127e1b3c3e287ad05560e1c390871308821a7433e85a512420f8c207831706e20e6c1ce895920a221da1c3d0950dba24fc2f3800f11a2021c4ac42bb837a238a155c7ad0f8a42541ff823b0aba068436e893f0db21b3c08c805705761c2c389872f12b20d4440e82ab061e2484137818d12090aee21c843b0c7218bc72686ed1c9508ee84a86dd127e1b640078439087a08ec4c085bf05761c4c1c38119089a24c41ff8d3d00ae1104482870b0b9a0fc4341896d01aa134c7fc87e0889b003c2df83ef06321afc1cb81710f4206421c3c713001e42544c0893f070e24c41d7c319072e0b9a1c3d0950d3a248433e86750e420ffc220870b0b4a0f8c6a182dd860a241215dc00f212a08ec4c085bf0dba24fc2f388d112b20fac1a884090576168c2e6896d010e453c32287bd018a241439a8f2d043624c40b182dd05621a2c34042dd88061b6408c80570d2209a446042bba12a179c468895906a208ec4c086dd127e1b6415d81190812003c84a80870f7a1cd4796893101721a3c34882dc8577102484a800f010e1ef439a8f2d12620ffc15d86bd0e221a2c34482dd920a19144b642bb801e16fc84a8439087e1ef439a87ed1a8e14c443b81630b02258c05791288477425436e893f0bce0b144ac840906a2172428e86d9001e3df447181cb08821c4c1ea84032242241401281190c8a1c24347896c839742542f386cf0dba24fc162895906a2003c1f588fb0f7639dc20485c912f2177c7868f0f046e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb41b9841e85570f24173410386de08640078c2705560d3c5ab8c2d0216178c396810321c60f94202869905fe2c0a1a7c2ab001e309c1a7821881fb03f417a434f8846151c58185c1019a170c396810310960f945ca8c2d1f3a0d3a155cbd1089a309c1558b56889b2f4410c85c30e5a212c217c305172908962be8baa81e703cc0094219843211340074219801e0c4c0078225160608642178b9488331a1c2684219844a2c0c2dd800f0832100c3258c2d1cd208644018c270e6a1a54750898f1d46015c062841517f108662dd8e691002200c39a87b70bae16ec10380cd069e14dc10c91111e2e12ec1e38bf90d061ecc69485291861106620c800e844b08941b7c313001d089614c8b570bb2003c20c841f0362309c19a88011cee3b041b78411044911361898c34844b30341128c2c889716ec2dc8b08887f192c21ec6910d16006a21dc1a51bc510e634d9070886b202c1f3861a883f0c4420f442fa20630b220fc31317291066185831317a110561f7821c87fb0ea405f43f38896133a1e7c7c507770e6c40e43a988023e621cecd2f017d08ae2ec822a870f39a43b88d6486df316461640318bbe0922001c0030061002e001800a86cb000c21a436380063d121afc0030e7d0d460018732869b000c39b42ff8bbe2552155c1cb18590a6e6658e9503ad09f62eb8b0c84b3175c554424d98de1b7a124c39918c108ae2eb8b628273182409c909283cf109c10783f90afe1cbc34282b71f423e220e5c5df00bb1a6c08a8f0d1dba41c2010cd031e1d003e01089cb001e283c0e585c300b90786224853e82b7165c2ca87b118e60ce2007c00f0042272c398815a8397003c0adca290bae2882007c0211396003c51485c30e62283c02ec72d1096079a007c021139601740e58a0f084e17ac0ad89eb001e072c02e81e113ba00844e58a0f084e17ac0ad89eb0362286c19a880b0f8a2004760820f055a3ddc5108405044a280c204882913f2332c74e8c6f086e34841bf869100d908961568fd909d21a64083907082b70b7c6ae40fd82b603f20f0c1cb061e283a0e5c05d0042272c0b9c72f1abd017601089cb00ba1cbc507830913d6161c007c00f133d03f603d81d680bb26d401089cb041e01741b98a1b084e04144258f890b92289419a88030e6a3cb44fc8d3d10ce01d632d89110f120c74306405d844a00844e582c313ba072c4da4021804228a42ec8021145205cc02e80750e5e283c07e89eb0362286c2dc9093020e0cd440587c5100239dc15684250ba20bd413c8a0309fa329c4cf83e71d1a27e207ec021145201d43978309141d008602e8173004203f4507407582e6017485a868b0d221a0c1b98a1b0df217441068403066a200c3db822b13d610941568f77000a2884036911102620314102822680bb01744da8249141e01d43968a29134a28840b9830913d60ab42128e692126202c08387c505ea021c0f040758492283c0b9840300ea05cc1b98c4e849305cc397824902e60084514852b14360cd4115c22b1001092683b89ea845739dc7868a2082e70894010872f189e25bc0b98225941e079e18789dc82e726d44ee80210e5e28a44d28a21060a39a44f588030e6a079c4fc87fd02e6267a0f3c72f07f23c7451286170776267a0f0c2791405072e50d8101120d06c6156896082e70fe41dd412992460cd207ec40100eb040c18489ea80bb177c510400f817e01742f58e8714063f840078f7c80bb44644d28074801f06cc0078a21061227ac07e805d0f861ee47348075a12a28a202ec087223226d2007c123001e0c245ee400fa12a01d40d982cf0246003c734830917c9003e40587c5010e329c1f2800f01d60892007c30915c9001e2e380d908c23eb2001c43d0876003c02e8571000e25cc00181070fc5000e7f08002800f000c09481cd00ba161c2138007001e16ec21d843d02e6175c3f185ef020e202c78a87c504fa218a0b9c05d0b0e000c213910510d104a602e8003084e072a03cc66100f1044608c832e8007000c02e81110ae22372088c003000e233402e800f022210642c3808710a2234c46341118006003c02e85bb0f861ee473488d480670ea440540078006001c02e84190ae2172409e88dc800f001c02e85eb0cca113a003c24d0b92000c02e82c5027a17ac2174003845600cc28e85c90006179c0049127000e1c3436081110e46261c0314111822204a42af40078bce001a004c5e70a3a1724384870f0d8a001e1e783d5026e4484394400383c208ac01981e700ba161c02e85d9001e16ec2f7840d0066149c1158545001e01742dd8009000e000c4008803101639dc39a87c51cc2086c7af8ca7036205ca0f0c22b0066079c2e4805d0b0e04f443181e111a624dc18c8397045600cc2e4813d11a624dc20885e70a3a01742ec800f0b7617bc86788011006068473b87a30e6a3de411b821b0d9e1c5c38986d50db2041c0b1836f128e14f413782590d8a243442482fe83cf017400783eb07de161c39781e18b92218c4bd89288067003c0f3824900660fac0f0424983ce10340f0403383ce0784115805d0bb2003c2dd843b006612a41248cc919ce1574375802c8067079c0f0805d0bb2003c2dd8207087210fc21d843d034200cc14d8391049a07f4100816304361d9c3d98ce3033a339a14dc05d0bb2107c007403383ce) (ReplayFast.packedGroup 6 0x27fc50c8409045a05ae784833482b7067401489a500c614740cc89f513621d7410785e90b9216cc20183e71fc207341ae80c113fe40cc7b58409045a0c6433084790daa453c3dd87bd00b210f4062879b02b614f2031c19d00520aac26a806302d6200c40587350f8a3cb40c1416b8052067426d822280c700a40ce82230bae0aac26a85e900c606f426d88011006202c76087350f8a3cb40b58fe1020e07fa26dc9a51cd113562be89b2855706742be89f6844726c450f89f51e5a1cd43de875d0556456a0cec19900520c4c26d819d09aa139411185bb1cd220044018e770e6a14dc8ab911b02c636745a88a8f1aca234c60342238bae2aec08584e30a3a16342dc8afd0bce022c7bc855f034211ac11144e596a62bfc2ec85bb21fe14dc8ab8c2302c6367226ac199033a147426d8313041e17a426a84e50b7639a440187350a6e455c88d81631b3a2a3c819846b0b9216cc25c8cd30fc5139610780290626067426a851d0bd217242d984b90806175c1ae82e11ed61d140458805066a2bf226ac3130b0e45cc548419d89b60c4c014819d08ca175c27285bb1cd220044018e771d821cd479684cf0216359489a84d5181513962eb8b01157616dc08584e39cd201cc89a8801082206842f38ec103fe2bd20cec4db062617a423285d709c616ec1f78e691002200c76087350f363cb488d819d043a2a4c06281bd1d421a5435e8fe1020e07fc6058319072e3cc419c44e380520c4c270c57d1601136e189802917ea2bac2eb85bb0bde200473b8ec109c2100c2e484db0a3a2fd410785e90b6612e4170c51d1fc20d7408382e089c30c4c26ec57d17ed136e59d810b1aca08cc5f384d583421352170c2e108d640ca26ac5e703fd134e360849d80da04ca0ffc6dd1a3a07fc2b2415b8d7a056a1aecfe10bd2147410785b3018207342138f7d18be071c4959031011907fe34c846b0a0d06660cc81ff005206644d2835d0bb210342f7880b0f8a456c4d285d90bde202c3e29093020e103411789f5045a04540bd88ed13c107f60fe899086bb06641ae858513850d760cc835d142611b628e849c86bb17b428a835c8333136c014831308da176426885bb0bde20044018e770e6a06643fe858518362a346b288d318090666189819889a3161457d446d862611b47fe41398b7604e2267cb5516763cb455d44af8b7616dc580410982122f3224fc5630abe07047e8449d84b63f82241cc1d15f63cb45f8425b837a17a412d8f6a88db17b428a917306b90dae31a867086bb4434264403d855a00f2116d15b010e26a20ffc585140d06662c28bf080c70664031910d077a128c6eb419d8a6e455c0b88c24830b11742594183941a27dc0aa89c882d728344d98087140104ee2ec85ef219e200448189fc81e70d741b58ec51c09039624180e50025018e0b589b3133a059c4fb4029841a10042f38063027645cc014851d0b9617f41d38809030a16cc2368449045a12e406280e1089a3de42b0819d08f213740ff818301e63d441c890d507ae3b2c24e85b914120c244f3449d88f612742f7849f100239dc171449f8bde200c40587b70f8a133c47d83e713e512764e08309137511ee2ec85d7138d0b8e4f18f0d141500a609d90f10051060615882d8805304ec2f6818108c60b8c36a86d9023210f41a3801100521df405784b685c713542f38ceb0ac6149424e418180c6284a046c2ad011905ee4fe89ef137e0556206915a81e7100400980f3030208b209dc5ed027608342f3851d0b9616cc736875509a2065209dc063091904ae66a811881f3175c838407fa2161a82039c5d9204d018e2f38401041a17440bd917309aa01cc7bc851d0bfa0e9c4048185199e234c36a86d9088216cc2b0846d093e404424d822702aa018c23c80e10e2e04ac7658ec501f204ec03f40f99ba236d46e68d7b1b9e0b8c27c407f9b2a36643518d9680e7134c231817b09aa17442f3820d1d62038407c801f098a03cc2d98523095e1594039847b00fe10f400d8011068e18fc15044af841a174423180e101f213142f685130802233c08c8555068e12bc26dc3131e6d13560e081b70939134e878817b8ba2179c106817b0a3a0ba42d98e6d1d62179c2f684d18a2640b468e84c98946130e1de8e1082f717442f3820d02f6118c736801f0d25118e345902b002105ee2f6829902f639b4289812f1b82118c0858a5082f743740bd91191d62083415684251d260d140088691097b219c1bf44a78cf6030426244a3894e074e0e984a28547113c2ec85ef100239dc151857d179d12b65df83971765129e0e984a6895717645ae44a7874a0e8453d44a3950a0e8c5f3449d81e63ac224bc57d140111b624b8808830710040c1900108d9125e8458cce892315f44e4448f8c06195423484b2891b15f42c3899c89170c741c744838906004a0f8c42303e1121e22f8e7089071f7c7d4448188ee006a00fc01f0a4a413223fc3b904ba025c877447390161f148ad444d83821132236c22d01e7038407944658afa30aa1edc3e707b617ba231c5870afa2a9a22bc3231eed114e1ec8d330fbd113e2be8b54889b06dc009441f802604b48724357888641ec1ab43e584ba3a7416b86fb193d0dbe10290450022181c855434fa0fe040a18dc72f02050bfe879831b002108668618d611561040e0818219001e)) (q (ReplayFast.packedGroup 6 0x83c1fc872f0efe234439382b70daa1c7a298c5d1027914b62f68513122910662c984188a53033c89b45278bae146e19a869b10023b0407c45179d8239dc10484bb09fe11ac2af85650a2e06843d983cb046903ce8aa82d704be03ca286c5870b0a29ba285c1011b5509ae022843d05b20b5c15887df04d6006a192c3250879141e2ec812889d7015c64942518b9209421a0c5d706690bf62c385850afa2a6a014c0290bce1cbc20d87270daa04f42d28f030cb60b141fc82fd1f22181433e8c850d9a0f8c1a0877e85ff15f453a423b882208ea0ecc39f03b1078e2dd81e282d30fbc0b4404b80960bfa273c3fb2149111e0db844687030e0476b44a985560d3a252c41d0949124e20684a88137101404d4399810e28aa163c399058d0d7e1af87d8868719245c842e18b7616e457040298052141c1a140298b0e141c27582e1081a1764104830f14ae00a42dc85ef10161f148ad8a69080616e42f38a730976139c68e86dd0842124a273c5ef10161f144008a6b09ce329c10685d101da0f1c3d98e9d0a2e140482742e185c2141c2c38a448a0f0c242754501855e0ac426240d78ea6035a275c4eb09fb161c53644f9860a2c6a249c3ab04ba203c140849289d70b842c384ea89db175c2ec8b5289d72a3c5488a4b094f16e40ad43c5a2a22bd2170c2e1094e0c242c38a7285c30b8425383090687161c53842db9f121b5436c8105084e083c201819d109610f438582fd0b9219f48158cd506860b6a170c4d50b72175c2f788011d82138c40587c510061cd414c84a705c213b41e28adb158e0fa61f48ca6878b19240438b6c85c316e42eb85ef10023b04271880b0f8a200c39a8299094e139c27682e109460f141f587fd1e522ec21e2cadb088a2b62170c5b90bae17bc4008ec109c6202c3e288030e6a12ec170819d084e17a410784f915b6329c1e383c509d61eca27cc0871a8e2f0a276c309094d13ae28b89751d3a19e434882af091a04da273c309145e021c535419d81d203740ce44e38bd2347439c869909c5129e2c384a689b709941ac44a794da129c155899506062972253d10d09b6129a02dc05b048513960228e9c89c7041c07c44a78bce083c0828f891fc23df425385590b6617247df44db8bce083c2138fe11efa046c02d8fbf0b0a14742e48a8d0b661174262911520de19fc37f8eba89ab1354155864289ab0aac25cc31306160c445b7426d814e089a027c26d009e012c11341098212413a249c4930d411286776862905a912661a386708257179c2af85610232070448c83830255125e2e3845f0a750aae01482ab1ead124e1588cb085fb244417e44918bce1c4c2b4448d8e021a2c82644818a3a394a23bc4770caa15920c0cf91030111a62f38d1c88b3117c87b444388863a720c0c1810d410e3601284770cda12ca1b5c2b100490d5e12e835686bb11e4040404d896212d4026866f08d103ce16b82d904ba09841ee87df01e60582171c2a506d60a72155c72f005108b62d781088423084472b86a71cb5084635286a91cb107c6108878283070b6431d82d282133fcc1f140f38a463fcc66a801a81cb12642498d8e805300a41b980290459018e2f481bd03e100a62f38029055a018c1fd85ed0306144c674808d04ce03cc4338eff02321a042d18d43228d00a60318109014a039401482a38afa28320adc38d1cd1042607280290b0e2652014c063055600a4052c5c912f500a6155917300c600a475086c702b604248008ceb025e0292084d17301ca17b409781091a1d00a6155917301ca00a458382a28557018c15586c91d420b82155c0e51f7d0426155810916a50aae085810d165903de1aa8d4d1e3503960728063030617b403180e50a2633a407b82678bce1a2c348886702323bfa07bc06301ca17b42898e2f01ee1a9471840f787f610941568ce918de01b4079c269055a39ba072c2ab01e60c4c031837322e6400434a8ea11a521b1c0ad812f142633ac052c0e504ce03dc22c80a521e90aae079831300c61a54694848c82773dc478d40f3845a17b407986d50db21c4c21e85131c621a9471740f38556018c2f6824f22e60b840148313134a00b42898491092e04ec0d080f30ac90aae155806305c314743648d290b92179c34586910a7214f408c8f6f0abe114424042ab86261232116c5ed189d056e389815a83ff1b2c24341fd8a3a157c03e8f78833b016c7be41998cae15920c1cea10d8e1b0c24e417b8b9a02e20adc68d0231018e0148199033a269403189f1135a282c1f7857d141a39a440088031cee3b0439a87b722ae08740b180c51b3a282425d84030b92445422484cd0d06056c4e08ea305c5056e2e4840305c1018e0ce806303fa0f9c0c181ff02b6200c40587350f8a446c222817b074223ec469898a82b7067401489a51cd2056a0ffc18303fa056c0ce8029134610348ad87c30f72136a0c1c18303fd088e2eb84bb0a0107fe0fe815b00c6067401484db10161f1422281cd135507f60ad8029033a26944d483eb03fe26f473488011006202c73b87350f8a398473188fb0342058c1c883a503f907fe0ce80291352060e031851d041e17a42e485b30972100c0ad80291fc20d74083903308d61f8a0adc029033a26944fa83e70eba056c23d89c7094223ea0adc19d0052018c0ad851d0b0e266c7b581cd0116) (ReplayFast.packedGroup 6 0x192216dd09514aa0d8c1fc8aa51556072c82c8a7880eb109c0828f89041e34f443382db00e90d8e84a836313420c4c54b4363a12a2a5c1b1895b09130c2453c4363a12a2954552850b212a2a9454b840d0ab229041878a67080621d4156842515561224242855b15060e843a380c51d460b4c8aa868305960c5c1b1455b952e099c17d8ab1151632e411d43638bbe12ec1f585c1081a0e843a38d49018a031c3dd87bd05a639dc39a879b0f6e095411b84ef099a0ce408983630f9e1d92244d095055a100c2878a9d0942192c2444559a0e60c3c5334555860a297229ac5c1228114ce1878313131914c623584fe85e30ab413d82f11f92011224ace51092a3652296c4030a59122620185330a621222299cee31eda381a298c6710a5b1a4401b4457855a107422b450b94f2072c55540cd8a16033c0668a2c8a17262406a898c89c70834200808c8993075425543539a521b2433c835305963b6a219c433041512e65c6864915f50d0e1a18afe8957128c1de8de2891712e43214475875634da238c30f1629106620c8128886b109c10782f388060bca1fbc51309910fa621380fd1f550f4e16a8f3d0e210d562e486830df60d5484b42f3863a0bca1dac57309510e0e62f8379855e00fc62d435f86222e421aac4490a810ade18e83ab1969055e1fb841b041a1cbc85a90dd1d62419c3bf81571f223fb439283e306f24302105c5eb084e34cc7be8fe1041e0fe42bf877f056e082a1a2c3f91f690cb617a807b1f9e3dda17dce95028a0484000426d863a108413642f399aa09b61d587fb00ae1b6c140880e81db041c476406587ba0f4c1aa403993a619244d64029807214cc2c38a8f00520aac4cc830d14bd00a601484250bce00e42998587151e01942da858b0b1e16442dd85b714722a8414c8405041a0ba45268a7f081a0f9c1d0915b09261eec0d08e770f4608dc0838f790d9e1b742208a870632224c65540658b0e00e42998a8f005209b451c820d102e29342ec90930bde041c40587c5061e297c076806521462a1c433844514fd09b62c380390a662a3c13682c5861e297a136c587007200a42998a8f0a6a2a7c54380331cd1074e2eb84aa8283147482740f3881210345a340a78cd6391a030c7e91cd100262e49127001100e603085870072029c07981410bae0cd4400880b1d821f14271830d07d2264a0a0c30d133503ce05380610bda144c1558587007216e407985d7066a200c3db8141065a26543438b988283175c19a88030e6a19240808989019e36aa079c0a700c217b428982ab0b0e00e44cd8a91019e0cb428540a780c217b428982ab0b0e00e44c680f302e6029a079c98d020211c45164061807217a440d80288073161c01c8061149603cc155898b061a290a079c58700720184525802901e603fe1878a4281e7292c1338535149e291c52480d38bae10d419a40618072161c2ac8a430a6228ac1798a4e8073161c01c82ab005210942ec85b90bde200c3db80610aaa446486e8eb1041a10142e880ff018a451415980bd07c6413c28e8693068a0044341911101a60c3c54840d3931a029e1898a5c80c314b401cc587058a04d401480f30282074c13681410ba208542dc85d90bde200c3db88011cee034c8498e61020e0184053869d0d3e02e4341830f10a6298401c81a914b5034e0a085b90bb217bc402881310061edc4008ec10a8a217c5428a5d0822433c0d681a90d0e01cc08380d3014f101421285e71dfe0bec17c91130daa1b641ee82b504f6029c00d426d8ba2101410684250bce1b742348fe90d3a0acc176801f0916073c075826c83a700a416285b90bb217bc40587c5100a204c40187b710021e8c76085e70a8a0ed442f8a7d14ba1a1c1c18a850632074c20890cf035a06a403981070a2e034e34c86ab152219ac33484bb09fe043c888847501a60d7a28bceff1e8e0be21c1c2c50b7217642f7880b0f8a0ed42f386dd08d21a641c143b5881a0c3c8ad8a58870716e42ec85ef1002145c54841418b7217642f7880b0f8a200473b8141025229747308d49010e424c0d0839114b6041c7b04141945a0c3c51a40f38b72161c2ec85ef10161f141628029084a179c156853f04ce100c29a83bd094608b483984c919ba3ddc079869d0d3e1c4c0a08383146a28cc2228a308707128c6a48a8514fa0ebc54941418b9200944958f7881e7100c13384250bce3bfc85186d50db243041c18121028210f407942c58bce17642ac91590a620b143bf83b50ab604a42be8a3c8ab728b452d8a59075e298a2acc0290e5e14fa005c16d02ca002a2aac8030e6a15543248989061a28d22aac98d145a04e452e40ed88020ab4076818282fb063c0be84db823a035e0908012807316e40879111212e00e41a880d6814f029c02b84da8aa7048413d82f88a9f107413c85479f0a13a2032c41d041a100415680ed00c907be13c8c4a83d30c3c565414d829a051c056850e83c70fac0f781e311f61d9c0f4890283df398c1f581e303de23ea29fc4250bce438c34e81370e4e1b5434f8403087a00da25ec30f1591099e2018425055a332c13385a50056455434180e91cde1c441bf82690d8601b2133c425055a099c8028e6f01d209a425e4535883a0ab4234869f080600040908145011a3be4191826a8a6742dc01441c78836179c12181c71caa))) (q (q (ReplayFast.packedGroup 6 0x31ac0ed412b815230bc25d8bd30256103c34d8b590bbe045428287eb0ef208e40d0820084bf1a0c01586910d16100c08c8c3504be09ae046864b0d6e10f212fc5db17a604ac34d8b59022a141476e8d04843f0fbc7c341bf87de414c35f8ebe811f41cc58285c10806108465f814516b22f4c2098c2f0d36177c08a90710fca1fac39a87790f2a08e40d0808f17a62d646178115082602a41d981f902c606fc062821f07860fbc1758bfb04de11d20dfc2d9028e0f74157881f0709023e210808f07660e2c1c482810649020612f895b16b202045cb8687037e2c142ae85c107e230bc2ef90b10fb61f8473b87a30ede087c0b180a9215e303c2088bfb1efe0c644b29053186a30cc2e4851d03f614f40d086c50d8208e41b6806d1a3106fe60786871d62437485990f1018a058c6198bfb1efe16f435f83ed06320cec645879e81032e5c3438c2f01022c142ae85c107e242c43f08793084a02a413c912b07660a7412a86350592007415482f68103256c5ac85df09763ac486e90b3018a06fc0e88c330122048414280810b7a11ac85887db1d8213fc2b6869908d230d212fcb97047f0c145e941b9847e048c0d981b9008a180a095cfe11efa32fc656811f023606cc09541a98bd6109c7aa40dd95ce0c1456b404b81ba012a095c983002503760b981a9028a41cc4ad842509ca04ac562826b16d2256c1338b43028a100c1568425045a14fc2f39073158a2d34054835104be09ec06280dd089a09fc5b38f7904021c4c145818c84ff09fc75b905284f7100c168426b884a09ac13d8b4284d72d9425d83eb028a2d3418c826b0f76329a0a6c40307a504ae212814509ca0ab4201840d029a179c29f8267045a04ac2e0914f018a0b467519155091a0474301412b884a05142729073161e12ec2ef907304ce2bcc0a28af908060ab4212822d0a7e179c054852d06a2095412f82f10d7a1afc58885c90e2214e429e812b05a23dbc24d815085e30c641f382f106710d462018ef11a960374341802b09190bc658785e70f323b043d182cb1dfe157c34c853085971b3c3898fe504de06320a6c145029a16b42a485df05950536212907316260534579827b999606b2135cec10f4615620d6c2ad08fd05360a2907315f2109415684030632423c08390a305ea15b434f869d1622053401285c90a5a0bc44b48710828b10941568403000204840a284571df209ac143869f031906a60b9827b079e06a41848bc707362ef463885c1010e453c3de80c50e6a13bc0b184428353170415c832b1efe0c245ef8bc703522cdc2f591731fc23df42138d3317ca041c08d81a10366022402285db0da202743c887a50f521e6c3db874504fe41c45f186a500b2425c12f844900a906a65e3891d17be31c41f585c1045e177c6a485b1229e124c3de85e701a2031c0d081a9035a1cd41a891570ef6058c2bf43cf82e6108465f83cf06122cdc5de859d19f60bca1e7c30917be2cdc1d085a286c71b6c171427f82e2179213dd07303830c24573404b82e617f41e7804b0a16256c59385df081a05cc0e08b8b010e0e6c3dd87471cee031411b81070c050706593856908fa2ebc5c188c30ada2eb2025c3cf061e2b5c2e882991d62437474690b3164e058c0e8804b17062eb40908091018a09fc5c585f30f321e7c3d187dd12ca0d8c5d78b9d038209ec1ae46038152051a1e7c6030bd645cc14c8fe11d0e041c30283eb061e2ddc5d78b8b0bb610e41e787ea8c0b0c3c56b46038c06142c2c98b268c070c3c56b8b2716ee3b442e88e8d022a2e0c2ffc43907ce1fac3e2834d87422072042c34d0109061e0bb8187002517f61878ba88be72eb45c585e58d7e1e2a2e7c5d11d1a42cc85a90ad0df1158e0d081070ac61c4c85145c38b920fbc2019157043a058c062853d0df63a8a2acc2ad084a176c3688fe504de063445182f485970ab4212840d08061d1c6a480c50f763a8c169818322aa39dc1658237020e25a435b85f3000915262a485ac89cb0ab47bf8ccb08ff11fc27245498bbe12ec1568425081a100c1f585c10e8e352424980c50f761ef47519155030639dc76087350f6e023411b84ef020e058c85189690d32219c35c84ff06aa15242ac457f810e1efc3a187bd0f360e6c1f5832b0afe172428e8f790a7a1b3c35e86f50fee3f722d8c5ad0396159c5f245ad988208ec609459d8b3a072c2d18391074209b45de45a38bbe10341f581730e8e352424980c50f761ef473b8735046e13bc0838163034202a41d9814b047a143a2cec30917bd002628e80088b330ecc7b04597964e142c5b24561975231042b08c128b2b164c182850b17bd164e5d481cb16ed15a6469824f175a15a45c1447d861e2ea40e58b771da20fac1d08d4909261ef40d0873509de058c1d9847d0db63e3223ecbaf175208f42878b9d08fa39122c8d0a30d3214c4248458182321142221c25d0772110a2bfcb3717c62ef42b4c3a11e5a1da46a44567978e08ec59b4565964e08ec5c545619a7219222aecb9701aa2c1211dc39b0475156e47d842b08162cda136c26d063a0ac4685454b8a961bd22accc431e5a300a2aaca3b01aa29821f9c66b0d550d8e2de84bb07e50b6e32c849884170c242aa41c7838e082a02dc5e900b505ce1b19095154a0b6c55581731482142c8408a668a17170434380d51976) (ReplayFast.packedGroup 6 0x1dcc0c7c79b02d105ce5588ef31515055e57c8a4116261b44010413f952e2d646078395034604fc5828167077a3fbc255413f86322a5c1ca83ed080a45ec0b18c2f0bbe3c3c01087730f361b8c19d40eb868a009c00f8a97060a2f4c06e84690d3a1a7c2c485831842070c61940dd8af230d200fc02702e6007c5cb8ba3164e2e0c0ab8ad71da217043fe87671cee3c3c5c5915904bd007e0b98027003e04fc07580dd0e5e106c0c781cf03de0e5460841ef82ce0fc40e78c3b1822177c18c8f0f0ee61cd43cd82bf042d073e2e0850b0ac2304c2f38411034643ac0f5418f8b2e2d7a09fcbfd0a162ffa075c027068a037661480818a1630ba00fc173004e0204075801f01ba431409f8395181d03765828b0b15f21cbc20d80dd161e177c01086cf0e4a1c9c34e859f21a2180415d413f804e02040b9801f218a30a402780eb027e10946078319034610443438ef3077a30d42f38c2f0bbe3c3c01087770eea1b3c40987a70e560db434c826f0d56199c14f413f804e04fa075cbfb02ae2bca040cb5902ae2b1200fc02703f2007c1a28b04803f009c02790c518521a1c2bc8c3508d230bc34c85df003e0fcc3558c210cce07ba00fc20d0ba2179c234869d003e1a648628c29080a2044760808105a213a40e782b301d6004c2c18227031e30ca0fcc2cb027f4314098cc2917a6072c61740b588120922058c13f05ba1a2434786c100da04c2013c1f912b60c3c01381f901622e8c1428ad71a2e2c9c5c584090aca329c5d787bb0f7a05ec73b873517060c547c1402783f20c3c05a81230e722ebc013857914cd02d61878b2703f202c45d182851a2e02d45c182b702f6299c65b8bae816b0c3c5938ed1081a0a1456b8d17074210ac24987bd03421cd47968bad016a299c65b8baf0bce3fea05ac30f050a02c45d181f91a2e2c9c1d08ed1016a124a1a8c0ab029314240a442b78b9a0eb414382b7228d0a1e1ff84250d8e0a1a09fc98f05ba04fc362869f026106463208190867335ac24f417b82f61a24347849d02321b0c228417b8b9a451c4c7817b0d8e1a7c09943158bce147419281630436162c11a81a106290c9628e85cd0a7a125c26943159ef21b5424e82eb8d8a121a143c6c305d601b4407894f050e015a05ac1a107660c9201ac42507fe17dc6b388af0b9a1a7434f844100da02d4012851f1ea61c6401a854107be0c52193c0a904f23f9c152829d0c6a01b44a7806903bd0c962bb83d1015209e487682a5053a18d417542ed8bba0bb2178c9e9046e0bb62ef8c4085d71734220894f00d10b4613c854f08820be2165c30515cd0b2660a823b18850ade252828f8d121a3c034428581621014187837d174509ee2bc8b68843f0f8c176838e81bb165406e40b184f60c3c5c58409043e2c9c21484c70096077465c8299084e2b5c68b85c1058e10c405887bd175a2e0c39a8d290b920ffc364821b02c60c245bb81231aaa1a5c31d863906b23b0c1ee83e884f7087c21484c700960c3c593830916ee048c39c825f8af22eba10fc429098e012c13d821f081a0c3c7688b8b04be2e0c12487750782345c3d38859175e0ba413fc583175900c62068bff00622fba13dc21f0852131c025827b04fe1b7418784a5170509fe1878ba917062ebc65b83c711f2345c15b8bac84f70c3c2c9426b845e2f940ed8c4084d31104393421f843e0f9c21484c700960e7c206842b0f7639dc187825f9da23c3c5c54239982e32f4620421f83f2087c36e8429098e012c1f3839f081a10ac3dd8e77083a0c3c13c8ed1092608dc0d081070a8d013e20285d12172013a10fc429098e012c2f8830f175d08462e080b083f30c241878b7683b725242ad414d8f361cec154814c837f0f5c0bbc3dd064225a2095c11b0152061c0fc4109962215b4589404b809630a40b9810916be04ac0dc81ac82570c3c5d14109809630a40849073161606fc608812b047605dc61f853f17b504ae0df8c1120e62c2c1f5839b194e08ec3dd8c3f0f46179c095826718762ff42ef83af0632124c61e82cb19a104ae0df8c1120e62c2c1f58ca70f7639dc0958bda837f05140d6c30917b505de1f583bb0f7639dc095cf0d187504260258ba3061e30a2047c3b9035a05dc2734081820e41c4617404b82e6012c04780808173100c15682d51d461094665826906fe1a7c34e88670b4a02e2047c109011e303c8398b05080604ac15684251a963a8c296825d018a2fec7bf8319037e30cc2e487110d8201b40c690d9051e0842095c109185e12ec0478c0f20e62c142018bd30d3604ac1c883b917f60fbc18c823904be30d48b986d916b2177c08a85050fca1e6c10f8c330b921c441b5814c82131a0c61784bb011e303c8398b050b82100c01581db07220ee45fd831904d608e45e982ad12b61094046864b16b210f435c827b021230d213dc31912ca423c3d281070f6e1c5430142398632103c34d825f186a179c8b98b590bbe045428287e50fd61e6c3bc821f1e4e08e212fc6d104bd09ae348868b08061b3c08c8c3504be09ac5e9425f8bb6103c34d90bd16b23f847be8107034214143f3837083b71a0c01586910d1630bc25d808f181e100c12f812b055a256c212808d0c960c5c21e8857064e1ae47bf81db0213179c29f8eff0e0209ec816810883b72d646078c350da206bc8478def020e)) (q (ReplayFast.packedGroup 6 0x21047f580dc80bb04240b382c91865006601f803503ba32e400f8031031e0064025c25d08062d645628b5f169a31fc16384310e8e1ef45b380c50e6a1b2474e84ef07ba349200cc01f0062097420180190b921b24694804b06b20f5c1ee8321063e3a7421e80450506024c15087970cda169c62e404b803e00c400c8d290d0600ac01a817f00960cfc09d82cd008a3ddc38e871703fa017209dc031003e34a4341802b0b9200d474e850102820172025cd290d920f943fd80450642024c21e8283213d006601a81dd031e00fc65c801f0062097420180190df6350c36186c712ea13ec16a80c501d20f8402588a9034605841a5813b01ba19b4557413b85060a243ef85a70bce448a00cc03503ba063c01f8cb9003e00c412e806f228e25d421b84fb20be167c2d280c501d204ec0cb8019051203743cb804b0346379435287891bcd012e6078c7f0095037600f803104ba00d40ee82a1015a2aba037c01f0062097401f803503ba100c345869101ba05e40ea813b0bce04642288359087a0f5c18f83810f2e01bc1504179806a05e40b38579188505e66f4801f0d221a2c08c86e30059059e0ee856f0431058620183570276378a06ec03f006a068c06e403f8062007c2018421007e0bcc098c5a50b5609a4199403f8062108400f803f07c20bca01fc421003e00fc0158683069209b202ec57900b903765e38179169900c600f908101ba00c4614818f160a170401a81dd1ef62fec0988c0f0632063c582801f055a00d420184250ffa3bd42bc876704aa30d47b482d3033a2d62018c0dd031e04c401a81dd1ef6007c156840302ce10240b08bfd15e62ffc04383eb0b821d1c21887bd0062031460087350f6e2d0c75191550b9213bc091803d1096058c1f48ff306a9058606e8425003e0ab40b081231f560bd40d0826f1109058618c840901ba109401a81dd1ef6007c156882902c23da43dd4167803e0ab401a81dd08062fbc57c8c110b8208441e48c7f1dea083c091803d04aa0fa40ce82d28263051400f40dd81ba04c45e98c29031e00d400f8c0f160a17040ee83bd17f62c140b383ef0632103c1ca81dd0806086c1d787670ed630cc3d1879d0b9221640b48c350d7a1474388868b0d2204640d6892b1fe106b65ac81a319be08c20bccc110396304a098c0dd031e00d46388309026105be34886c5002105865af8211158904c60e08bda81bb00d4098816116b2443406e4161835a00d40ee8f7b0262063c1848ae7177a2cdc10883c905ce2f8c0e6857917c904c601a81dd1ef604c401a816f081a05e40b081c195ce08445de416182c2103411783e703b60844587416f806a15e402e85d1041a179c23486dd02de147489086a10cba157a0bcc22f18762ff45ed83e703b505be184858317c505860e58bfe80bb31041768be500ba30fa09fc3d907ba0ecc1c2404b95f21d1c6084035809604fc00f80f10d2a0dcc3978a9712ea007c201869501e23a8c1b9872f17a60584607840f21be2c141038c2f0d363a8435e8f7f17f605bc1f7831916b2177c08a82e505ae0aa412a8fdd079a1e642cd803482c3007c201869501e23a8c1b9872f1d42070c61a82e505ae0ac431f80690ada30cc01283b305023f5a025c01f2102012a09fc13f02f205840b7cfe11efa06cc167801f0d2a3e8a0b0c01f08061a540788ea3091102ce04485a10b3e090c12083d7023e0b3c0598160827f04fc0bc801f080603c434a8ea303ce07041f5801f080603c434a8ea3098e31fc15c813506122f7c48e8bc70ace177c1cd808704d6124c3dd87bd034239dc39a8237021e073c5f185bf2282086c0b780032015073e2f3808b1ef1070600f840301e21a54751801f08060df40e0413f827e007c65f8145091104fe00f813f02f23a8400f81450912070e234824f11a6073a09fc1c302f2007c0a2813f03cf0c2459b413f803e051475086bd0d2a03c4184897517ca0bb420680f107d62ef41d0855b09261eec3df8e770e860bc42a581070cd604fc5eb41cfa21640ac35041c3803e100c0bc837d028a07020c7d073003d05e6214804a82e704748894157864605e48434149834a1322013c0ab0405007e00f802720fe2e5a0a1c713228601b2040c1e71fc1007e83f801e806b3b04282401f803e256c040401f806a009c5cb801f076e00d40138b97216e00d45c1801f004e2e5c59381430b9a1dfc1d88b8b1de604f45d74143806a2c9c2c98ba2806b052400f814303ba3aa4025802707723aa41ff842502f630d42b68c330d92062c1ad85f7006a0f741ef811d024222620a4c01f004e05245ac83f9060a3aac59b4149803e050c85b81dd004e012c5fd90df160a05246078ef3075e30d461981338a3a0bac2f38133093a1b5436083388293077402583b3064d050e00f906d010104fe056814880433c3c01087730dc6063a040c027047d007e013801f01022e5c533872f1e3a09fa040c01f0a86007c0138a97060a2f4c0408c2902f60372040c027027e0204582413f804e2a5c2bc8c3505d2160c61940eb8b9a12941d5828f050e451a00fc027003e17340758b97164e299c5c18ebd02860aec56b85d30d7a0d145c581c31e1d03ae00f85cd004e03ac09f8bfb150604f42bc8c02827f173409f813d02ae09ec52a41578b9a0aec35e81430ba604f475e815702e615e411c8c170387) (ReplayFast.packedGroup 6 0x155454f406b94722a1c0438a8e802b0fc42dd821a801b005419581a50bda3f84091800d189d015e1628a8e802b0a6400685870bda06a42a2832b034a108c10781c1002a048c09385131efa0a6c0808dab019a14cc547401587fe108c1078fab002a239c79f83e300ae01ac1d580f706f60d640eb8d2b1ae601ec64382a11f6634a207bc05704ca0a2c34b82f9228e1c4c34f806d0b4213aa035c3ff06a603da00ac3dd063a0fa2006cf7d0656069407585eb03521514211800d18b63f84035801502ba430a02bc6c70d86015c0368d6e838701b417b415d8b8e1b248a4815c81fb0f7407e405d8a3a083c2e3904f097e01720d4c1a903830cac20b81a480fb0ab41fd8d4080f301f403c41bb85663ea20d4c1a90656256c0d241a982060cac0d2817b005106960238545034a06a20d6ca4b11ee2a120d4c0070082011c0d48309035a28d42dd8a4b02b62a420d6c7550612151489d41a98ae6011a0d2c72f1e3a430a0cec5851735011e2a18046832f161c55141918afa276a0b0c57d164505062dd85b7158101262c38a52808f01040a0804702c201241848b030b76056c616418f8b0e2a52024c049030f0c240204049808205840a080470091060625c8c1882cf12bc0ad8afe809301242dd815b03da029423240498b0e15f40248a3482c3001c020816702c105fe0b18d7682cf01041848007008205040b380a5089d059e01482730291011e0b380470a5e161c1848a9482cf059c0bcc309085d059e878830905d23efa0b0c30916ad011e29780470051052618484f8828313540814041828215c40508bb3014201040038b2902c205248398ad90afa2ee45dd83eb0bb2234c5d88ca707361f0c24987b903420cd40e78bb4829302840b38148828315c40508140827b172409e416781420c3c5b54161814227840b0804b16d50586050830d02932ecc2b88141977604f405085c90afa2ee2050c041076e0282088c187040503be2dd85b715c502860208007014203bc2ec8571027616142be90f117aa2f845728cff11862f645e28033066903be2b88b348143010400380a10082029412790f10afa2f3c5e18ae3081a0e6c056c3eb08590286052857d166501060568543000e01040508273022203bc27e84710282078c04a4141861e295a088c58705fd010624584a90a8a024a003c111000e01040a48141176505266939173027715c45e841118082001c0568d2709f901060038041022204ec0a0c72f035104ee8b9812b8ae22fe2088c111025600a4397843282570b0c088c041000e04262c38a7c81cf0c445bc40dd8d720ca2034d10317e90106020806901b901e603c8fe3189901a60348fe1195a3df408d905b011103762138e7301ce001c06e8040820b0fec08440dd87f604140c5917301ba04261dc8356820b0c2c15140e78082020424540e586be282a020c427000e010473980e701ca161c2b88a9481cf161c2138e7304150396139802881670c145664041816617ac213820f038e0aac02040b38bd6109c1078f7d18be02cc24540dd884e083c0828f891222196c158824c81670aac1bc405b8ae244ba024c0a51601001e0248007061202cc65f8fe11efa2ec46568bb70236022402d85bb07d639a4187880b16d61f144c183911e5102ce0038309015b161c534405d88c2117c088400780920c2400380ad00ba45cc2b88ae4815b001c2c38299145d001e00385bb07d6028403484270bd645cc7f08d330236061c056880310161cd43e2821d010e03145e080d508862db2056c57117b20d045ee40a18052024a003c0071fc2046c7be8089013a17ac2138d33030e42ba04ac30f158d001e00380938b0e15c453b400784e6001c2be8075861e2dca003c5e9041e001c69484d71ac501be2c38571147d01a688483ad0376072409540678baa0962003c5eb041e358c26084bf0a3a07fc08c832f03fa23140c9800680bb3a3486380e701b602ca02dc29915b10126024804b8ae212a2024c429091501162b8810280830e0c7be403f8b8e09d201ac4f31dee117c146403181ca125200fc0a1012a004a00cc01f003214ac00f801901e21a544ba801f00323a84078869505ae18fc17282af056200c42f5842708063a8c01a81dd007e00943cb8fa300b6114c7be81c5077a32b415280ad00cd00fe88586cd03021abc6264031803e0064078869512ea00d40ee8f7b003e006420186950b9a03c47508fa305ca0b5c1ec82b104c200fc1de8031004a052470a85e70f2e1aa4709403181e23a8c88586cd03021abc018872a807f007c00c80f10d2a0b5c13082e5055e0ac41ec83dd1f46100c7508ea30b9a01a401f802505023f5c1c782950082051a01fc6cd032200c62d48cd709ee14242334019806200fc00f8075003100fe00f803503ba00c400c8435084e17ac12e84031fc23df4699803f12ea10dc16a8049008a14041ac86fd11b500fe7f0811b0bd6097434586910df61c0426288db11360b3c2c08119013e10f43298c4c80330064840801e803300c401f8019006a077400f82ad080610941338cb903aa06940258cc7067a31bc21f404b83aa10ea00cc01f006200fc00c9073006a077465c806f00ba012a037cd3d04ba100c387870b086e13ec2cf85a50d86335439487270cb6006a02ec035003e00c401f801920e63c7469e868b00de1b0c02b805d130e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cb40588b2281b3440450540a596362d4c88189c080cb2cf41a08b3e802b036400a81c700ca029407b8b8f16de072c5c840f78bb204a41828bca81b300540e3806501b22b345b785bb02b62e4206cc01500ca036407b8189060a04ea0c0c585179103de2c283051791029600a8065014900560ea85bb038e176403280d900c603dc00a8b8f16f20cd41f7880110061e8c39a85c90436058c2b88585172a060428e85e711a6120429e83c508b61b042088319072e01b428b40158bb204a42b88c270a3a234c603806317e616ec2ec85ef0b92200c39a879b002a454c0b181af0a7903de0ea85bb00ca036403180f716f20fbc5c88e6910061cd410e821b018a058c1b08585171903de0ea806501b216ec099805b08aa14242b88c2d1cd2200c39a801501ee454a0d7c6bd035d07560e385d900ca03640318aeb159a075457e85b90d0e0cd440088030b921e8c3db84d10ae202ac581851d0bce234c57f8af50056425c2088319072e413c22485170cf60e3483741d58266447a0e3c06501b201d455d8b1b0b7602045a8829303a902062dd8b531cd2200c39a801502c615c42c28b571b3a2d3a032c081038e0364032830f03b615c42c281e703120c245ba4189815614240c441938426064a0f3c30916e102060e381e701020c3c0edc3eb0b7617642f681e91002200c4058e770e6a1f147308e63228223ec0d081da83d30cd47348b9e81031764031830f159e2b24040833483cf071c06c81e7061e16ec2068063026615c45c081e3174d079e06c830f026615c456a41c780ea071c0a441d786122c520e3c0d900ea018c0e381a903ae0c3c0f384091632234c2b88b2483cf01d40a081e388e639a20e3c0d903c60c3c2dd80b180ea02c40e341e380ea04cc56141db8722058c062823d0a1e02a40a541d78b7616e455e40f782c603147e240b190161f1403a8063162e111458c80f7016107260ad8c2a82e301040ad8bf481b3036403a81c902e22d545808b930a0e30920b8c4af00c613840b8876d0e6a1f7440181d50bb217ba0eacb1b16a2035420c41af87da0e5c1608fdc82e305c40d741c981b212bc2be8b0100c62fdc6158e6910061cd420a8f37018a0d42030c4af0906018460d40f7876635b2035c39300d5036606c80f70b760724187857d174a39a4184880110162dcc73b87c51cc211140d08599170d0726031830f0afa2dfa07bc30f01ed0206400880b1cee1f147308445034202020e0ce6902830c3c59040d980ea07040a0812702a215f406c41c79cd22c820e0c0630afa2d020a4c14908e106f60b88b93035f3cb45bc41718c920054612817117e506a61878b1682a3200c39a8f2d061e2c8a093c075061e2aca040c0650b3207a203ac081035e01d4093815108ba02fa0b9c3431845054603a8fe10352147412d412780ea05447f08125024e01642408172835f054424541a982a205ce2b88172833b338476441938b8e16cc260803e82f344042dd89f313e2035487f853482a301d42b88151032602040bc419380ea15c40a8895b16ea0c3c0408bd082a3441c08f811b00b206f4123846c80eb0a6403a4083873a108c10790dd0ba2020c202862105660dbc1f140758afa064c03a8081172501d603a857d032606742b881730cca0544580419d810228320c9c57d00ea0c4c18789da83170c444d641838dba035a0bbc31322c905ce040810282d70c445664161861e27420a8d1031855050e4f8806980d22de206bc3b321d901d6040807481672f841848c3080eb02cc8b990bf12b60c2403a40b3816602044ad80071e5a1cd43de8cbf22e6200c2b580d70b6e39a461640b38102256c05940d7888a2f141808b8881670194052c0b315b902562ea827c80cb0c2404a40638656018c2b8804680c7003403180a50772062c3648d290bee0d6c68a806507ae0c8418f826500da25a40b980d6814b018c00680a5038e3c7206fc3131371018e00690f101be018c0a1816081bf17640a1800d029e03dc127817b082e037c024857d010e05ac5d0414f8ae208920a1c30f00c6050c20b844e82870c3c20b84e1061e15f42ec800d1d5242fc094817b184904462ec910081ef15f456940eb8afa067206fc57d170d028e29490cd163d027e5c28387172101ae0d7849280c7256c006806b082e028c031804480d700341dc800d1fc20494093811080c74004031403980722822024c57d1725003604f832b034a03ac17d809f065606940758587055a030c014806722f201240e0809f065606942c382ad001a05742f788011006202c73b87350f8a06b403580df11ee28cc4998534809300a40e0809f065606940758587055a00340248aa3031e2a241cd833510161f146a49179147d03ae025809e81bf0e6452440c3884a332c1fd80f10186455404640c387f60ab407880c300fa0b640c18177002503667348b60813f027c0e0857101ed027e04f80d91e3a0bf206cc09f0392142471a409f8656069407581a9065606940e4842507fe1b24457817b028600340ea85210656027c0d240c38566047426080df0185007e284801f029e054409080d882ef04840bb409f82e6154c06c801308c2064c04f8262839f175411541c983523c7419581a502f6071e2b8831a838b35ac1a58d9c83530cac0d2817b218505762dd85b9147103de2c38029031e03361878a6480f7) (ReplayFast.packedGroup 6 0x45cc1848bd4812b0c24597407d810e0c24595407587423e3a02dc05b210a005202dc01520e601f4195805b00ea2aec00a809515ba2bfc054c15b0d3616340544095880617641568425028a0b9488f822d15fe2bd457e853f09760d0420885b9100201cc8678ec1020e06842c8407d80b601d455d807d15fa2bac00a802b0082072c57f407d95d60054061804104e2059a03ac05b002a007c0dc8add1fc245cc0838aff012a146c05c8afc80b701d403e805b01a6031c02d80d3061203bc2b88ae503122b7a069c0150b72163c2da840d0bb208241f382ad05ca2c1c0a283a115ee456c249831900d61ef40d0844b029a179c7bc869104ad031e18482e080fb01d406c807d01a63f848b98107018d036603a807d01a601d48b980b90ae22c22069c309156902e6195803880fb00540dc82ad05ca2af40a28abf01a62ae203ac18700ea10342ec80b9066a200473b823503423b042dc9093020e005420182ad000201f457488f715e21094851853f045a2bbc34c8491097614c205cc01501722bb403e81868173100c07886951d46061a03ac015003e2adc03e830900e901f600a802b884a01f466580b909b61a0c34881bf00563a4a063c0950ae22c342ff8ae4807f064c01f40b18052063a054c5df11d1029601481968147181c2c040a187ce0d3203ec0e900f9027e2c3815c813b0f54098403d841e00f2048c0411779021619581a4808f0cac023408182be037203ac32b01410126330848e8073005434a80f108063a8c75080391fc23df408d811f01120164230809d099500e68158427221645cc65f85eb0d423ba4395401f8372001a00ad06d002a01d400f8048802b42cc00a401f802a42cc00f80750109007e00a90b3002a01d400f90bf00723cda03ac09f00ea17642dc80810bde103423940818b72020403a830f0121027e0408075081a0c3c00f806313ae2dec8ad87bb1cee31645cf409180c6274469d8b7c81030054187801f2166053c01c80ea80eb0c3c03a80df061e01d40408b25002a007c03a90b300722c8c2bd8b1c81030c3c00a8075216615b4591405b881a17641ed4039a1ba3ac40e880912232036c22681752166045c20f8479096212cc46b829106b9007e02d803900ea2c6c00a801f13a602041988b930b6e1b9c5b784470306027a042c3110545020600f804480b70c4401c801f002a016c19882a280b70c4400f8039002a42cc081856d141900e602d801f0072005202dc313061e007c0c840398662011200fd0df002b02142dd820700720054083807500c613b4040801f00e617bc89a83cb082220044018ec10e6a05cc0de805b171e2e1425d822311a61d7c2a68b9480b7018c01c8085003e02042dd8015020e01cc03a84ed0bde200c39a81bd0822192460388d30ae2309a00fc039010a007c051801500ea42447b2812f020e16ec07285cd010239a40398803077e1cd410e821b02c63cb4052813300b6314422a86c50d82067429d806d0df6169c87140a5941a032c5c940a380c6050a00fc081007201d427680850b76005408380730bde44d420383bf0822104c40181a10e6a087410d80c502c6007c1b080a3014a02ac7968c0b04f20ecc8958fe7027e19bc0e140a58072018c26e40a380823cb45e7401f810202142dd8015020e01cc01c8413003e0604099805a803f020404285bb002a041c039803900ea13b42f788030e6a44d40d084130822018c00f8f2d179e302c054827907660d8c06b401f820e01cc208817117ce047400f4081807201d427680850b76018c58d81290bde2d4440187350102133a042c039159a062c00a803900ea2aec0428afd0b721764104810715fe12ec19a8073226a20041e584111d821ecc57a822301f2153434c84691605021601c8015159a01d455d8107060a2b7408e801f15ea447c2088133095e01ca00fc0a907663d6c13c801f05c61a7c0514039861e00e405285d9002a041c20682371cee1eec09c808500c6456c4e840a5810a0c3c03a80de810b00e400a8085020e16ec8494085814a00e400a807500c606a4042830f03ad021609a85bb020e01d40ee82df023a04840a08e691002200c4058ec10e6a1f1473191411e5a11140b68165061e2c7c45e8b231632088c07c80c701621a640098469013a2c941d0846f0e7a02141d982791b1502c60da8156814b00e400a8075029216ec03a8063023a04841878b17164239a4401880b02a21cd43e28059228211140628b1906c2234c58e85751649028e36d81de8073049c2ec8015020e103411b8e770f76018c8ad84bc802b01d400a80a5014613b405885bb0bde200c39a803921f201a429b8b8e816304044d68acd15762bfc57e80cf19e1028e052801501b201d405181390bb202c407bc40d0bb216ec1ed40a38b7603dc05191410e6a200c0e040f788f643fc4e240d9824e459406c830d15a103662f68c788163018c0bc89d080d3018c03440a580ea17b400a8063016203dc2dd80a501b2274c5bc8b91013e1b9c734810b07de2dbc4018dc1226a1cd428a81a11e5a087410d8b93018a058c0ab81bb025a07ea06cc07509da03642dd8063220627c41828e6913c6200c39a8f2d141a04cc2b8800e81ef02c400a816b135902c600a806302ee16ec058840d02720c3c4ec81e313a102c62dd807500c60c3c58b8b211cd20c244018b150e6a)) (q (ReplayFast.packedGroup 6 0x183c36080111ad63fd426b8499151a0ef425180a680a741fc0018fbe808b000c5258001080603c434a8ea3152202a45364027808a0c4c0138059008a0e8473680151d62038c86e83e71316176424981a10afa26740298571069e265c2f38d34808b41fc02a8044803b14b400e405b80da3f6202cd07f00890156013907f00aa39b483f8057802a0c4452e4055932a00541d382ab217d009e83f804500aa009c1898571095200542be899c804f41fc02a8313134a15c408184a90a3a00544c5898902aa1ef439a8027132d0116022802980520aac00a4055a0fe0154155801514ba292c4ca81111469015683f8044803b3f6413c801c808f018c00a8a5906062642019cca50f6900be28984b6805710441f78d08804f05fc8ab401f8d1e1a2408c400b81e2001e34a84031d45001686f800180060034000872f218a001c2ec80290b0e15c40528a3f0afa04a45568a650b92001455484a714ed0006001800d0b0e000454780070bb208bc0588335100239dc0d6800b14da051452e8129146a013c202820d0d0e1084402881310061edc2dc802904f22a4485880c5044e15b4549817d09d20be41ee86990bf61c4c10f86ab06ce3cca005c0030b0e00045478007094e2a42000c00b000e1034001800d0bb200a42c3801f14fe2a042dc8335061e01cc4008a59020e39dc00088f714f5007e005800700061764014858707ce007c551806b150e051402b401f8b72001c001800d00160f9c20685d900e617bc0838801101639dc3e28e6111f606841c88f610945002e00180070052161c2b88a77014a129c5544007a0fe000c2c380070016292c83980fe80170a64003c0070006161c014857114a5001e001800d0052161c10780070846048c00f8a7d061e002c52c401f8246108c00180290b0e007c54780b1146a17540948a5d000200f407e8faa803f000c0148587003e033400f85870006015c2f58003004e081c2ea83e70246083c04f8587066a04a4400880310161cd43e2821d1e5a11145318a5b0b92456c1e584e900f60acc15a84bb098a3a3c3d940278b0e0c3c516401f8246108c10780030052002e0058faa800f161c00180070006007c2b880b0803f000c04f80290b0e019c2f7880b0f8a15c40508a7680170ab4000832c800f02140038a468007005400f83f500b6009c00a801f055a16ec201842500560514001800b17ce04ac20890cf0bce14fc116856300e5002e02d80270b76176400f8015055a0b9400185ef100a204c40187b70f361cd440087a3028a00ac212840307de15f420a9157018a058c8aa82d31d46023412a8683062e02040058411072e42ec039810721460bd434c826f0dc21aaa005cc09180e302c84b85c9089214ea001c015003e0514005802b084a0ab41728403004e176402d80ab090a16ec0ee840d01ee02b41cd8bed124a2fac73484bb0a5a20044018805212639dc76087350f6e204c0838113021e39848a08e632146031406881530d3201b48aa8ea300060d9427f86ad1f92023434187c90aa2415c81890970d5645846cd4027802a007c1fa8015003e06e4013802f011e2cea017c05b004e005400f81b9055a0b940a2802b00ca00cc59c4027804e0cac00a801f03720ab402d85bb08060b945a8814509da15f45aa85c9000a0cd440187350b8616bc177808c800b05142128403055a0274387870d011a001434882530cc60632013c05b002a007c0dc82ad0b760b940a2802703a603cc1ed4027803e00540dc805b028a15f42dd80270ae20d045b18b4916c214fc28e84450ed2170a013c01f002a06e40a2840300b616ec401880b0e6a1edc3e291411cc6021c062816316922d2c75184bb0c961a0c34584cd004a078200fc0152102016c00f80270b7615c40238171004e061a00fc015210a009c00a801f030e2cec2b88046804f00548428027005e002c02d857d0b7603dc0e4805b015603dc20985d90b7617bc03988011006041c08a8e770e6a08d420a9157034203140b1814b0ae230b42f3907509361202017c01521020054201800b004e016c2be83ef065616ec07b8bcd179e39a42e488030e6a1e6c20a9157018a058c8aa83610ae22f4428e88d3209e14f45df84ad0a021af48328fdc804f0054842800b0156016c2dd8571004e15f402a805916ae2d4c5aa81891cd22d4440185270e6a041c017841480b3016c2b8802700aa002c02d85bb0816456c3de873522ae058c3e187b90742453c062857d015600540a391550bde39a40e78b6104a207ec28e85c9089a030482740558afa16ec5968b3100c219cc03e4027801600547f08f7d22e6046c08f808900f203a4013857d0165009e02c80ab08ba009c0c2829700a9018659a88d31665002e2c2800b00ea176400a82ad00b616ec201814500560b9425085ef1006202c39a87c520fe16ec10a8be91a9201845f891570ae2058c2408c1e80eb00540dc805b0b762d6c734880b0f8a06e40a28b45010e41fc5a740398bb2103403a400b802a420402d80390b0a16ec0058041030e02e2005c05b007216142dd81350016025405cc15b1835025601c80f700b5002e1f785d90b76243c5e4840d02aa0e843de87c30926453c7c787350f72455c734800a807300548428585002a00e400f804106122d3a01cc32b0b0a02545e48b4f1fc200e40838c1b0a4e306204ac571012a) (ReplayFast.packedGroup 6 0x1ca03fc0010736011403c407d874a0e8c02e804500320e94039400180023dfa03dc001104d01e60008a0480ef00044f6407580022dda039c001142101c60008a1c80df0004607406d8002289a035c001186501a60008c3480cf00045ac406580022732031c001152d01860008c2880bf00044fd405d80022fea02cc00113bd015e0008b9680a30004582404f80022c2a026c001136d010e0008a22806700044d0403180022f4a017c001142d007e36c8d108033000400c40139efa1b446d9400d8066004c00f800d069e43740f98347015e016200fc01f21ba05d400983471d62005c006834f1e4a00bc00884991d5a45cc2f386570cb2079477f84471e7203d2017c013003e42cc8858498803f00341a790dd02ea42cc00983471d62174400b85e7003e00bc0fa8477052200c400884df00bd00c6008819f1f660be402b402f801a0d3c86e8175223242cc75885d1041a080420f8447017a413c28985570099007e2f3820d20561b3408c86b119d602f407a84c48027437400981f7216600bc0288017008614540184013a1ba007c0f981752232005c75884050ba200341a7820d012e004c05e80bb209e122c21281830459007e0178017009e007a017c00d069e43740ba90b31d62179c02e81f700c211e407a8117005d018625a824b09650176006834f21ba05d488c90b31d62107c05e80e30356045c05782010aae12ca02cc4991d5a066202bc057000231f202bc0011422277c18089ec809300044fd83a11421010e0008e911841007e14e82db054d005e841800d069e007c02184010b8a0ea473682291cd617d42f088cf08c6005c006834f041a14442628ceb08f2026402484b3068e02da00fc057036200341a7820d0bce007c37c80110d221a2c08c8eff00da3ac429180e10919007e1068401011a1acc114801e80af0164189805680b3000402b84010452118c736800d069e2f4c5fd8c330d7e30bc08691730a2604bc7ae807f1ba5015e0008a1100a7000418489ec806f00040d3400da1e200cc0064035820e068420e827901ae04fc110400d801a434c00080351fbe27ea01ac00d21a6003401a83fd010500d601b803500970c4c023c0010c2900d601b8035000200342718f7f062e0c4c0008c0f16b2435c61740418002303c7798b58806b003401a90b3000201042b68b66808317741f383a111f61eec73b80ed13c900d68598001006900e6000830f13bd003600690e100650036000800d0072024402289ec807300342b6800100721d048788c00807300e48788040808b0004038404180020c1c4fd4039800243c45fd400d8532003419580338e5a00ca006c00d062600de00090b30ada289a006d083001a00048598277006b15b461940339d6242cc37c90b50c6e174410685e30bf2442c81586cd01361ac426c8806804f00040d38a10801b003401390810069009e8599095000204bc2ed8b59185228445e98c330a26082408584bb0a3216f40198438801b003401380358e5e173a013c00d002a1cb42e74015800230ba006c56d21023b4c6154003804a3fd2000c0270002018c21282ad07f600540014005855a0fec2128014800700040138063001a000c15683fb084a097474e80051a9601dc1b48c6e802b083c005cc6f000b0fec12e864b087a352a000c015006a0004013800b00060014187858714b100d600a804b06260054002816080530ecc00e4015800a41fc00a8b3b004e256c002907f002a2cec01389f1005200d457580690d2a00f4750898f0d6600dc325801a806f1a542018036806b41fc00289f10362039a00ad07f000a00540018108802b1764002907f13e200a400a803515d644041da8b78806b39b40734015800a41fc00a8a7c805341fc00280290255009e0138005030d009e002907f004e000c0428108804f161c00280410096011a002c005004e00d401c858700020a640018571008a1f0c3dc80530bd6083c28e8d6305d612fc260811900ba31347d2906f0cba0092029ca3f00ce0dd2022c5710002000c222915b08160c3c02281cd14b6002c5354045951229940a28a768073161c01380350002001414c80030bd6083c83f8571152228d454a85d70b76358c2f784c11006017439a915702c6120201ac587006a41fc01c804b00ad00e683f8995002b012c00a40278b0e0014195907f004e000c0008e9f00720c3c2be8a628073100c07886951d423a8c815910b0d42313435786cd0c7e0b5a013c027006b15c425480150a65009e83f8571095200547df401f8a5a1b32002c587004e000c0228005003e03fc1d083e70bb2055420684930f8606843dc857d007200d400085cd000639a42dd858500de28dc2f3851d0a1235ac22a8f7905d638d437d8e5d023100d60018a3b0b76453c06280348073176400183751479007e02280270002000c20180f10d2a3a8c00f83091489007e0008695080603c475183a107ce000c2ec81550072124c3dd81a11cee15f40298059022a007a02cc00101e200d2029caa71e1a29d200fc0010006024c00f850c806b161400080031fee2a6400fc5e71ef2142436c86d5003e00d2002c005004d01160138001000641fc0228a5d0ae22a540298a350b7615f45498a91060a39a453688030e6a455c02ac1630649014e2f3800100060cac83f820d080a0c1453680531ac622bc25f849d0232))) (q (q (ReplayFast.packedGroup 5 0x58c082401d80be0004039840d07d610ac3de8735003a040c2f3801f02f601c432480590d9234a434580a30879007602f840d07d610ac3dd8e7709e223dc01988c300f1000e397800100260194039840d009a0fac21587bd0f361cd41038f2d00da000c03c823b0632040c00e8077004e01c402a878b0436085c19b86bd0b1e3a8439d82bd00b1009e03983eb08561ef439a8f2d00da14742e086490b86016200ec40d07d60072001c04d0e5e0004009806500e610341f58003004b01dc00ec4f50085000e026872f0002004c0328073081a0fac21587bd0e6a3cb403687bb1cee000c00784f111e627a401a8032800711a436e85e7003e234c34e80030066009410881d900e203143478d6b08b1004e0158059004e004c00e807720fe0c24039402ba0fe0c3c0394027a0fe01cc03c8409002601340008f7d0342009c019858300da0b1c3dd87bd0f461e6c015802d00be273c3718168805b09c4680402b807201ca013c013009a41fc03c9173001e1b447be81a11fc201cc2048001004e3134821802b00e601e41f583bb061e01dc02c8983017d009e8b984270bd600047338c6d00f245cc00786d11efa06cc0d080730812009c015c7bb0f4642641b8805f062e17dc2b6806c804f109c039807907d6083c1dd830f00ee016401e864b10ae415a009c5eb005601e4026907f00e6004c1dc80331fc2041c2c1806d004e1a64043802f0f763b040298713005a1b44081851d038a010c2af807108d612ec281405380260ee4019858300773c74036402f806600bc34c80730b0601b403c80870f82204c335892d0d55009e01980270b1200ba013c0791efa06840008c4d0d9e01cc20480870f761e8c1b883170f7a1cd4019858300da3f840138427041e0714038864900b20fec749803a802741fc015804d077a45cc039807900be021c3dd87a30026003a015c3b300664434013c579001d006e0338061002a00ac028400ba00e05a2002c005197e17ac21180190036015c013807f080600f4156820f1fc20914092800b08060ab481880811d42123407d4005803201cc00d8027000201fc002851300a6011426140538032006c02b802700fe00142898001007a3df41bb8e10800b00042f58057007a0c5c201807b03620014750898f00a2017481882e700a601aa03fc5eb0846006c02b8fbd0079013e027807101aa0132027c0cf0196013a029c8af0d82032200dc019062201ca001c0030035012628e85250335011e397803680470064000c04907220004023831d008a0c3c02c83fb0046014a024c04706260122018c30b0061011e000807307220c2c018801d008d0006000807f008a) (ReplayFast.packedGroup 4 0xc4c028402580820172010d095004200948428027862600c2012c02106160c4403a4021a12a0c4c4af8004801b04d4006400b8822068c005858b0041002e00586e303d5007e28e81fd1ef206dc01f401d806e000a009c0190011003e023800280130114001c009000617440078e8d0065003e00480030eaa160c0364009801e41fc001800d003a004c34990dd02b2138c03b80090085007600185cb0026100483f807300be0034019839f07ce083400780651cda17c447d81951cca040c3dd87bd02c61e8c3cd801d00f21474827902d08d1007642786e30f15004e0158058801f0a640014009a0fe01cc205805f00060034019839f07ce13d403240038012000c846804d0012003c009807900be0ebc09e806c8027003c0018f10801f003c001801300be15b401d4013801e004c032800900060fe477980790ea215e401940098006004c032804d00e60004004800f07d6386c4a0823b00660ecc03c4009809a01cc1f5801300ca103400080031c3610ac3dd87bd1cee1cd40218f1100f20fac2ef8f0d016a01dc0199063084a1a7409b800900da3cb41dc805e8007004c032804d0e5e01cc000840d07d60094001805f0e5e0004009806500e6103402683eb08561ef439a801d00da16fc6a3914f043600cc00f8059009e05ec2b6800e803f)) (q (ReplayFast.packedGroup 3 0x1742bc8069002a042c2ef84690d3200843b987770e6a1d1473a87fc804300542ef85e70dba08dc11983c903420b9c7bc806a803f006400f40178032000c007802a802321e4001804b0026005c0088405041a21e486e801f055a109404681f10d660814349816f00b5007e0138002800f0b0c21385eb000e007c660400780060b0c0258007004d007e001800586260012007c019001d006e00c8002801341b4000c027026a0024006802100020c4c025805d0052009403781030bce00b400f801a805b022c00d4001826a00040108009005a0c4c033806b00ba0b9c79683c90ece39dc62c8014805b04d4004800d0057) (q (ReplayFast.packedGroup 2 0xc0048005041a174486e8eb12232012482788a5002100268ac8003826a0074117872f026a000c0048e6d009500362bc831a800700240018045001a0fda005c3bd1a01002600a801700060114189800900ba019c031800b00dd005600d800580020064001801f000a00640018013002e0c4c011806300ce) (ReplayFast.packedGroup 1 0x425400d80470626000c0008062800704d400e800d001e000c0ee807d002604d4002910d000e002a002c31300cd000e0ee8135008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28959 : (runProg 6 (evenMask 217) (s28959,get4 s28959 0) p28959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h40 h44 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4842,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5633,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z139,Z4131,Z139,Z139⟩,⟨(R u84 Z971 84),Z4985,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,Z6066,Z1815,Z1815⟩,(R Z2731 u125 125)⟩,⟨⟨Z297,Z4346,Z297,Z297⟩,⟨(R u24 Z1203 24),Z5141,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1999 u40 40),Z6358,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u126 Z3198 126)⟩,⟨⟨Z496,Z4655,Z496,Z496⟩,⟨Z1400,Z5437,Z1400,Z1400⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6784 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,(R Z4877 u103 103),Z714,Z714⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5712,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2525 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z4155,Z180,Z180⟩,⟨(R (R u84 Z1038 84) u88 88),Z5022,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1850,Z6134,Z1850,Z1850⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z332,Z4403,Z332,Z332⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6442,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3255 127)⟩,⟨⟨Z512,Z4746,Z512,Z512⟩,⟨(R u60 Z1426 60),Z5474,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),Z4916,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4196,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),Z5066,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z6214,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u126 Z2978 126)⟩,⟨⟨Z383,Z4496,Z383,Z383⟩,⟨Z1337,Z5240,Z1337,Z1337⟩,⟨Z2187,Z6562,Z2187,Z2187⟩,Z3328⟩,⟨⟨Z547,Z4773,Z547,Z547⟩,⟨(R u29 Z1469 29),Z5523,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z922 84),(R Z4958 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,(R Z5998 u40 40),Z1756,Z1756⟩,(R u113 Z2615 113)⟩,⟨⟨Z281,Z4234,Z281,Z281⟩,⟨(R u24 Z1154 24),Z5106,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1961,(R (R Z6310 u16 16) u80 80),Z1961,Z1961⟩,(R u60 Z3054 60)⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1368,(R Z5285 u103 103),Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z6666,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3413⟩,⟨⟨Z568,Z4813,Z568,Z568⟩,⟨(R u93 Z1496 93),Z5566,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4850,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5655 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4138,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z988,Z4996,Z988,Z988⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,(R u126 Z2768 126)⟩,⟨⟨Z308,Z4374,Z308,Z308⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5159,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2069,Z6382,Z2069,Z2069⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z500,Z4733,Z500,Z500⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z4889,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z5720,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4160 u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1042,(R Z5030 u103 103),Z1042,Z1042⟩,⟨Z1857,Z6150,Z1857,Z1857⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z347,Z4427,Z347,Z347⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨Z2145,(R Z6502 u40 40),Z2145,Z2145⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z524,Z4755,Z524,Z524⟩,⟨Z1440,(R Z5483 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4925,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5923 u40 40),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7733 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z259,Z4208,Z259,Z259⟩,⟨Z1120,Z5089,Z1120,Z1120⟩,⟨Z1931,(R (R Z6235 u16 16) u80 80),Z1931,Z1931⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z401 u80 80),(R Z4524 u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1348,(R Z5250 u103 103),Z1348,Z1348⟩,⟨(R u44 Z2198 44),Z6582,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3351⟩,⟨⟨Z555,Z4777,Z555,Z555⟩,⟨(R u29 Z1473 29),Z5532,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7080 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4091 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4966,Z927,Z927⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z285,Z4316,Z285,Z285⟩,⟨Z1167,Z5115,Z1167,Z1167⟩,⟨Z1967,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1967,Z1967⟩,(R u60 Z3061 60)⟩,⟨⟨Z472,Z4596,Z472,Z472⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,Z3452⟩,⟨⟨(R u44 Z575 44),(R Z4818 u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4854,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z4143,Z172,Z172⟩,⟨(R u84 Z1024 84),(R Z5004 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,Z6102,Z1828,Z1828⟩,(R u126 Z2778 126)⟩,⟨⟨Z316,Z4384,Z316,Z316⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5173,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6398 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z504,Z4738,Z504,Z504⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z4908,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1655 u80 80),Z5732,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z4166,Z189,Z189⟩,⟨(R u93 Z1077 93),Z5042,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u108 108),(R Z6166 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z351 u103 103),Z4451,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1322,(R Z5227 u103 103),Z1322,Z1322⟩,⟨Z2161,Z6526,Z2161,Z2161⟩,(R u127 Z3300 127)⟩,⟨⟨Z536,(R Z4760 u103 103),Z536,Z536⟩,⟨Z1445,Z5509,Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4930,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5958,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z7742 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z265,Z4220,Z265,Z265⟩,⟨Z1140,(R Z5094 u103 103),Z1140,Z1140⟩,⟨(R Z1948 u40 40),Z6270,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4530,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨Z2209,(R Z6598 u64 64),Z2209,Z2209⟩,Z3366⟩,⟨⟨Z559,Z4800,Z559,Z559⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7148 u40 40),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z957 u20 20),Z4970,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z289,Z4326,Z289,Z289⟩,⟨Z1192,Z5121,Z1192,Z1192⟩,⟨Z1972,(R (R Z6334 u16 16) u80 80),Z1972,Z1972⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z478,(R Z4623 u103 103),Z478,Z478⟩,⟨Z1383,Z5421,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6698 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3460⟩,⟨⟨(R u44 Z585 44),Z4827,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1508 29),Z5598,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,(R (R Z7398 u16 16) u80 80),Z2469,Z2469⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z4868 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z5708,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z4148,Z176,Z176⟩,⟨(R u84 Z1031 84),(R Z5013 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1838 44),Z6114,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2787⟩,⟨⟨Z323,(R Z4392 u103 103),Z323,Z323⟩,⟨(R u29 Z1255 29),Z5210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6426,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3245 127)⟩,⟨⟨Z508,Z4742,Z508,Z508⟩,⟨Z1419,Z5464,Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R Z6859 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z750,Z4912,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4171,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,(R u113 Z2939 113)⟩,⟨⟨(R u24 Z356 24),Z4472,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1329,Z5235,Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z6546,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3320⟩,⟨⟨Z543,Z4769,Z543,Z543⟩,⟨(R u84 Z1453 84),Z5514,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2331 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z906 u20 20),Z4953,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R u113 Z2605 113),(R Z7804 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z4227,Z270,Z270⟩,⟨(R Z1145 u88 88),Z5102,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1954,(R (R Z6294 u16 16) u80 80),Z1954,Z1954⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z440 65),Z4535,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2231,(R (R Z6626 u40 40) u64 64),Z2231,Z2231⟩,Z3378⟩,⟨⟨Z563,(R Z4805 u103 103),Z563,Z563⟩,⟨(R u93 Z1490 93),Z5553,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z967 84),Z4974,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1800,Z6046,Z1800,Z1800⟩,(R u113 Z2714 113)⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨(R Z1197 u88 88),Z5133,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (R Z6343 u16 16) u80 80),Z1976,Z1976⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z489,(R Z4631 u103 103),Z489,Z489⟩,⟨Z1390,Z5432,Z1390,Z1390⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6716 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3467⟩,⟨⟨(R Z612 u80 80),Z4832,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5602,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7406 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4843,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5638,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z141,Z4132,Z141,Z141⟩,⟨(R u84 Z972 84),Z4986,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1817 u103 103),(R Z6070 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734⟩,⟨⟨Z298,Z4350,Z298,Z298⟩,⟨(R u24 Z1204 24),Z5142,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2000 u40 40),Z6362,(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u126 Z3199 126)⟩,⟨⟨Z497,Z4656,Z497,Z497⟩,⟨Z1402,Z5438,Z1402,Z1402⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6788 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z715,(R Z4878 u103 103),Z715,Z715⟩,⟨(R u93 Z1593 93),(R Z5717 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4156,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z5023,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,(R Z6138 u40 40),Z1851,Z1851⟩,(R u56 Z2841 56)⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6446 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨(R u60 Z1429 60),Z5476,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4922,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5838,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z244,Z4198,Z244,Z244⟩,⟨(R u24 Z1108 24),Z5067,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),Z6218,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨(R Z2188 u108 108),(R Z6566 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3333⟩,⟨⟨Z548,Z4774,Z548,Z548⟩,⟨(R u29 Z1470 29),Z5525,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7077 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z923 84),Z4959,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1759,Z6006,Z1759,Z1759⟩,(R u113 Z2616 113)⟩,⟨⟨Z282,Z4235,Z282,Z282⟩,⟨(R u24 Z1155 24),Z5108,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1962,(R (R Z6311 u16 16) u80 80),Z1962,Z1962⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z459,Z4571,Z459,Z459⟩,⟨Z1369,(R Z5286 u103 103),Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6670 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3424⟩,⟨⟨(R u44 Z569 44),Z4815,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5567,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4851 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z5656,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4139,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4997,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,(R u126 Z2769 126)⟩,⟨⟨Z309,Z4378,Z309,Z309⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5160,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2071,Z6386,Z2071,Z2071⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z501,Z4734,Z501,Z501⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨(R Z721 u80 80),Z4904,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5725 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z4162,Z185,Z185⟩,⟨Z1065,(R Z5031 u103 103),Z1065,Z1065⟩,⟨Z1860,Z6154,Z1860,Z1860⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4428,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z6514,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z528,Z4756,Z528,Z528⟩,⟨(R u84 Z1441 84),Z5488,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5935,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z7735,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z4210,Z261,Z261⟩,⟨Z1128,Z5090,Z1128,Z1128⟩,⟨Z1943,Z6242,Z1943,Z1943⟩,Z2992⟩,⟨⟨(R Z402 u88 88),Z4526,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z5251,Z1349,Z1349⟩,⟨(R u44 Z2199 44),Z6586,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3352⟩,⟨⟨Z556,Z4778,Z556,Z556⟩,⟨(R u29 Z1476 29),Z5533,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4092 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,Z4967,Z928,Z928⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z286,Z4318,Z286,Z286⟩,⟨Z1174,Z5116,Z1174,Z1174⟩,⟨Z1968,(R (R Z6326 u16 16) u80 80),Z1968,Z1968⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z475,Z4602,Z475,Z475⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R u44 Z2243 44),(R Z6686 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3454⟩,⟨⟨Z579,Z4820,Z579,Z579⟩,⟨(R u29 Z1503 29),Z5589,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7305 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4861,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5682 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4144,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1025 84),Z5005,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1832 44),Z6106,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2779⟩,⟨⟨Z318,Z4386,Z318,Z318⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5178,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6410,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u127 Z3242 127)⟩,⟨⟨Z505,Z4739,Z505,Z505⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4909,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5733,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z4167,Z194,Z194⟩,⟨(R u93 Z1082 93),Z5058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),(R (R Z6174 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),Z4452,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,Z5228,Z1323,Z1323⟩,⟨Z2171,(R Z6530 u64 64),Z2171,Z2171⟩,Z3317⟩,⟨⟨Z539,Z4761,Z539,Z539⟩,⟨(R u84 Z1447 84),Z5510,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6984 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4061,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z7758 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z266,(R Z4222 u103 103),Z266,Z266⟩,⟨(R Z1142 u88 88),Z5095,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,Z6278,Z1949,Z1949⟩,(R Z3025 u63 63)⟩,⟨⟨(R u1 Z408 1),Z4531,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨Z2215,(R Z6606 u40 40),Z2215,Z2215⟩,Z3372⟩,⟨⟨Z560,Z4802,Z560,Z560⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z7149 u40 40),Z2382,Z2382⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z958 u20 20),(R Z4971 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1788,Z6038,Z1788,Z1788⟩,Z2681⟩,⟨⟨Z290,Z4328,Z290,Z290⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨Z1973,(R (R Z6338 u16 16) u80 80),Z1973,Z1973⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z483,(R Z4627 u103 103),Z483,Z483⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨(R u44 Z2249 44),Z6702,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3462⟩,⟨⟨Z593,Z4829,Z593,Z593⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R (R Z7400 u16 16) u80 80),Z2475,Z2475⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z4870,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5709 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2518 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4150,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1035 84),Z5014,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1845,Z6118,Z1845,Z1845⟩,(R u56 Z2797 56)⟩,⟨⟨Z328,Z4399,Z328,Z328⟩,⟨(R u29 Z1267 29),Z5211,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2090 45),Z6430,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u127 Z3246 127)⟩,⟨⟨Z509,(R Z4743 u103 103),Z509,Z509⟩,⟨(R u60 Z1420 60),Z5466,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2309 45),Z6881,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z767,(R Z4913 u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5791 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1096 24),Z5062,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1873 45),Z6194,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u24 Z359 24),Z4476,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1330,Z5236,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z6550,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3321⟩,⟨⟨Z544,Z4770,Z544,Z544⟩,⟨(R u84 Z1456 84),Z5515,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2333 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z907 u20 20),Z4954,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1752,Z5986,Z1752,Z1752⟩,⟨(R u113 Z2612 113),(R Z7808 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z275,Z4228,Z275,Z275⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z1956,(R (R Z6298 u16 16) u80 80),Z1956,Z1956⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z446 65),Z4536,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R Z5269 u103 103),Z1359,Z1359⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,Z3382⟩,⟨⟨Z564,Z4806,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5554,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z968 84),Z4979,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1811,Z6050,Z1811,Z1811⟩,(R u113 Z2719 113)⟩,⟨⟨Z294,Z4336,Z294,Z294⟩,⟨(R Z1198 u88 88),Z5138,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1994,Z1994⟩,(R u126 Z3195 126)⟩,⟨⟨Z491,(R Z4632 u103 103),Z491,Z491⟩,⟨Z1393,Z5434,Z1393,Z1393⟩,⟨(R u44 Z2253 44),(R Z6740 u40 40),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3488⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4833,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7408 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z618,Z4844,Z618,Z618⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5653,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2507 113),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4134,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,(R u56 Z2746 56)⟩,⟨⟨Z299,Z4351,Z299,Z299⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5143,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2001 u40 40),Z6366,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u126 Z3200 126)⟩,⟨⟨Z498,Z4675,Z498,Z498⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z6790 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4883,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5718,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2528 49),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,(R Z4158 u103 103),Z182,Z182⟩,⟨(R (R u84 Z1040 84) u88 88),Z5024,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1854,(R Z6139 u40 40),Z1854,Z1854⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z340,Z4421,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6494,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨(R u60 Z1432 60),(R Z5481 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z4923,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5875,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7697 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R u24 Z1111 24),Z5068,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z6226,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 Z2989 126)⟩,⟨⟨Z392,Z4518,Z392,Z392⟩,⟨Z1343,Z5248,Z1343,Z1343⟩,⟨Z2189,(R Z6570 u40 40),Z2189,Z2189⟩,Z3335⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨(R u29 Z1471 29),Z5526,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z924 84),Z4960,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1761,Z6010,Z1761,Z1761⟩,(R u113 Z2617 113)⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨(R u24 Z1158 24),Z5109,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1963,(R (R Z6314 u16 16) u80 80),Z1963,Z1963⟩,(R u60 Z3056 60)⟩,⟨⟨Z465,Z4572,Z465,Z465⟩,⟨Z1370,(R Z5287 u103 103),Z1370,Z1370⟩,⟨(R Z2239 u108 108),Z6674,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3430⟩,⟨⟨Z573,Z4816,Z573,Z573⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4852,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z5657,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4140,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),Z5002,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1826 44),Z6094,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2770⟩,⟨⟨Z310,Z4379,Z310,Z310⟩,⟨(R u24 Z1215 24),(R Z5166 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2074,Z6390,Z2074,Z2074⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z502,Z4736,Z502,Z502⟩,⟨Z1411,Z5454,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,Z4906,Z722,Z722⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5726 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4163,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1070 93),Z5036,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,Z6158,Z1863,Z1863⟩,Z2893⟩,⟨⟨(R Z349 u103 103),Z4432,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨(R u44 Z2151 44),Z6518,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z529,Z4757,Z529,Z529⟩,⟨Z1442,Z5489,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4928,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5939,Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z7738,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,Z4211,Z262,Z262⟩,⟨Z1131,Z5091,Z1131,Z1131⟩,⟨(R Z1945 u40 40),Z6258,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4527,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1352,Z5253,Z1352,Z1352⟩,⟨Z2204,Z6590,Z2204,Z2204⟩,Z3357⟩,⟨⟨Z557,Z4779,Z557,Z557⟩,⟨(R u29 Z1483 29),(R Z5534 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7099 u40 40),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z4968,Z934,Z934⟩,⟨Z1770,(R Z6026 u64 64),Z1770,Z1770⟩,(R u84 Z2664 84)⟩,⟨⟨Z287,Z4320,Z287,Z287⟩,⟨Z1187,Z5118,Z1187,Z1187⟩,⟨Z1969,(R (R Z6330 u16 16) u80 80),Z1969,Z1969⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z476,Z4603,Z476,Z476⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6690,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3455⟩,⟨⟨(R u44 Z580 44),Z4821,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1505 29),(R Z5590 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7343,Z2435,Z2435⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z671,Z4862,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5688,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z4146,Z174,Z174⟩,⟨(R u84 Z1029 84),Z5006,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u44 Z1833 44),(R (R Z6110 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 Z2780 126)⟩,⟨⟨Z320,Z4388,Z320,Z320⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5208,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6414,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u127 Z3243 127)⟩,⟨⟨Z506,Z4740,Z506,Z506⟩,⟨Z1416,Z5458,Z1416,Z1416⟩,⟨(R u45 Z2304 45),(R Z6857 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4910,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5738,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4168,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5059,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z6178,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,Z3318⟩,⟨⟨Z541,Z4762,Z541,Z541⟩,⟨(R u84 Z1450 84),Z5512,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2329,(R Z7045 u40 40),Z2329,Z2329⟩,Z3593⟩⟩,⟨⟨⟨Z87,Z4062,Z87,Z87⟩,⟨Z883,Z4932,Z883,Z883⟩,⟨Z1749,(R (R Z5970 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z7786 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,(R Z4223 u103 103),Z267,Z267⟩,⟨(R Z1143 u88 88),Z5096,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1951,Z6282,Z1951,Z1951⟩,(R u127 Z3037 127)⟩,⟨⟨Z429,Z4532,Z429,Z429⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2229,(R Z6610 u40 40),Z2229,Z2229⟩,Z3373⟩,⟨⟨Z561,Z4803,Z561,Z561⟩,⟨(R u93 Z1487 93),Z5545,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z959 u20 20),Z4972,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R (R Z6042 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2708 113)⟩,⟨⟨Z291,Z4330,Z291,Z291⟩,⟨(R Z1195 u88 88),Z5127,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,(R (R Z6341 u16 16) u80 80),Z1974,Z1974⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z486,(R Z4628 u103 103),Z486,Z486⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6706 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3463⟩,⟨⟨Z594,(R Z4830 u103 103),Z594,Z594⟩,⟨(R u93 Z1528 93),(R Z5600 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7402 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4871,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5710,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z4151,Z178,Z178⟩,⟨(R (R u84 Z1036 84) u88 88),Z5016,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1847,Z6126,Z1847,Z1847⟩,(R u127 Z2828 127)⟩,⟨⟨Z329,Z4401,Z329,Z329⟩,⟨(R u93 Z1281 93),Z5212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6434,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3247 127)⟩,⟨⟨Z510,Z4744,Z510,Z510⟩,⟨(R u60 Z1423 60),Z5468,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z768,Z4914,Z768,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5797,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4193,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z5064,Z1101,Z1101⟩,⟨(R u45 Z1886 45),Z6198,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2946⟩,⟨⟨(R u24 Z365 24),Z4491,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1335,Z5238,Z1335,Z1335⟩,⟨(R Z2185 u108 108),Z6554,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3325⟩,⟨⟨Z545,Z4771,Z545,Z545⟩,⟨(R Z1462 u124 124),Z5516,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z920 84),Z4955,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,Z5990,Z1753,Z1753⟩,(R u113 Z2613 113)⟩,⟨⟨Z276,Z4231,Z276,Z276⟩,⟨(R Z1147 u88 88),Z5104,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R (R Z6306 u16 16) u80 80),Z1957,Z1957⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z447 65),Z4563,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R Z5277 u103 103),Z1360,Z1360⟩,⟨Z2235,Z6658,Z2235,Z2235⟩,Z3385⟩,⟨⟨Z565,Z4807,Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z969 84),Z4980,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1812 u103 103),Z6058,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z295,(R Z4338 u103 103),Z295,Z295⟩,⟨(R Z1199 u88 88),Z5139,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1996,Z1996⟩,(R u126 Z3196 126)⟩,⟨⟨Z492,Z4651,Z492,Z492⟩,⟨Z1394,(R Z5435 u103 103),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z6779 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3489⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4838,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5620,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4849,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z4136,Z163,Z163⟩,⟨Z980,Z4993,Z980,Z980⟩,⟨(R u44 Z1820 44),Z6082,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2750 56)⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R u24 Z1209 24),Z5158,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2002 u40 40),Z6378,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u126 Z3202 126)⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨Z1408,Z5447,Z1408,Z1408⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6791 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4884,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5719,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2529 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4159 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5029 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1856,Z6146,Z1856,Z1856⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6498,Z2136,Z2136⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z522,Z4754,Z522,Z522⟩,⟨(R Z1434 u20 20),(R Z5482 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2318 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,Z4924,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5899,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7706 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4207,Z256,Z256⟩,⟨Z1114,Z5088,Z1114,Z1114⟩,⟨Z1924,(R (R Z6234 u16 16) u80 80),Z1924,Z1924⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4523 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,Z5249,Z1347,Z1347⟩,⟨(R u44 Z2197 44),Z6578,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3339⟩,⟨⟨Z551,(R Z4776 u103 103),Z551,Z551⟩,⟨(R u29 Z1472 29),Z5527,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,Z4961,Z926,Z926⟩,⟨Z1762,Z6014,Z1762,Z1762⟩,Z2628⟩,⟨⟨Z284,Z4314,Z284,Z284⟩,⟨Z1160,Z5110,Z1160,Z1160⟩,⟨Z1966,(R (R Z6315 u16 16) u80 80),Z1966,Z1966⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z471,Z4595,Z471,Z471⟩,⟨Z1374,Z5293,Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z6678,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3451⟩,⟨⟨(R u44 Z574 44),Z4817,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7303 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4853,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4142,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1019 84),Z5003,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1827 44),(R Z6098 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u126 Z2777 126)⟩,⟨⟨Z315,Z4381,Z315,Z315⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5167 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6394,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z503,Z4737,Z503,Z503⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R Z6840 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z4907,Z724,Z724⟩,⟨(R Z1654 u88 88),(R Z5727 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4164,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1076 93),Z5037,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u108 108),Z6162,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),Z4447,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1321,Z5225,Z1321,Z1321⟩,⟨Z2156,Z6522,Z2156,Z2156⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z531,Z4759,Z531,Z531⟩,⟨(R u84 Z1444 84),Z5494,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5954,Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z7740 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z4212,Z263,Z263⟩,⟨Z1139,Z5093,Z1139,Z1139⟩,⟨(R Z1946 u40 40),(R Z6262 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2999⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4528,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2207,Z6594,Z2207,Z2207⟩,Z3359⟩,⟨⟨Z558,Z4799,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5535,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z7146 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4969,Z936,Z936⟩,⟨Z1783,Z6030,Z1783,Z1783⟩,(R u84 Z2670 84)⟩,⟨⟨Z288,Z4322,Z288,Z288⟩,⟨Z1190,(R Z5119 u103 103),Z1190,Z1190⟩,⟨Z1971,(R (R Z6331 u16 16) u80 80),Z1971,Z1971⟩,(R u60 Z3067 60)⟩,⟨⟨Z477,Z4604,Z477,Z477⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨(R u44 Z2246 44),Z6694,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3458⟩,⟨⟨(R u44 Z581 44),Z4826,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1506 29),Z5593,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7351,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),Z4863,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z5693,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4147,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),Z5007,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,(R (R Z6111 u16 16) u80 80),Z1834,Z1834⟩,(R Z2783 u120 120)⟩,⟨⟨Z321,(R Z4390 u103 103),Z321,Z321⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨Z2083,(R Z6418 u40 40),Z2083,Z2083⟩,(R u127 Z3244 127)⟩,⟨⟨Z507,Z4741,Z507,Z507⟩,⟨(R u60 Z1417 60),Z5459,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2305 45),(R Z6858 u40 40),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z4911,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5769,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z218,Z4170,Z218,Z218⟩,⟨Z1091,Z5060,Z1091,Z1091⟩,⟨(R Z1870 u108 108),Z6182,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨Z354,Z4471,Z354,Z354⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨Z2182,(R Z6538 u40 40),Z2182,Z2182⟩,Z3319⟩,⟨⟨Z542,Z4763,Z542,Z542⟩,⟨Z1451,(R Z5513 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,⟨(R Z904 u20 20),Z4952,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R Z7803 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z268,(R Z4224 u103 103),Z268,Z268⟩,⟨(R Z1144 u88 88),Z5097,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1953,(R Z6290 u64 64),Z1953,Z1953⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨Z2230,(R Z6614 u40 40),Z2230,Z2230⟩,Z3375⟩,⟨⟨Z562,Z4804,Z562,Z562⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u20 20),Z4973,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,(R (R Z6043 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2713 113)⟩,⟨⟨Z292,Z4332,Z292,Z292⟩,⟨(R Z1196 u88 88),Z5129,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R (R Z6342 u16 16) u80 80),Z1975,Z1975⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z488,(R Z4630 u103 103),Z488,Z488⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨(R u44 Z2251 44),(R Z6710 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3464⟩,⟨⟨Z605,Z4831,Z605,Z605⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z696,(R Z4876 u103 103),Z696,Z696⟩,⟨(R u93 Z1591 93),Z5711,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4152,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5021 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1848,Z6130,Z1848,Z1848⟩,(R u127 Z2831 127)⟩,⟨⟨Z331,Z4402,Z331,Z331⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3254 127)⟩,⟨⟨Z511,Z4745,Z511,Z511⟩,⟨Z1425,(R Z5473 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z4915,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1106 24),(R Z5065 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1905 109),(R Z6202 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z380,Z4495,Z380,Z380⟩,⟨Z1336,(R Z5239 u103 103),Z1336,Z1336⟩,⟨(R Z2186 u108 108),Z6558,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3327⟩,⟨⟨Z546,Z4772,Z546,Z546⟩,⟨(R u29 Z1468 29),Z5521,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4957,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,(R u113 Z2614 113)⟩,⟨⟨Z277,Z4232,Z277,Z277⟩,⟨Z1148,Z5105,Z1148,Z1148⟩,⟨Z1960,(R (R Z6307 u16 16) u80 80),Z1960,Z1960⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z452 65),Z4564,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨(R Z2236 u108 108),Z6662,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3410⟩,⟨⟨Z567,Z4808,Z567,Z567⟩,⟨(R u93 Z1494 93),(R Z5561 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),Z4982,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),Z6062,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2726 113)⟩,⟨⟨Z296,(R Z4340 u103 103),Z296,Z296⟩,⟨Z1200,(R Z5140 u103 103),Z1200,Z1200⟩,⟨(R Z1998 u40 40),Z6350,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u126 Z3197 126)⟩,⟨⟨Z495,Z4652,Z495,Z495⟩,⟨Z1395,Z5436,Z1395,Z1395⟩,⟨(R u44 Z2255 44),(R (R Z6782 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3491⟩,⟨⟨(R Z615 u108 108),(R Z4841 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5627 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2497 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28959 ok28959)
