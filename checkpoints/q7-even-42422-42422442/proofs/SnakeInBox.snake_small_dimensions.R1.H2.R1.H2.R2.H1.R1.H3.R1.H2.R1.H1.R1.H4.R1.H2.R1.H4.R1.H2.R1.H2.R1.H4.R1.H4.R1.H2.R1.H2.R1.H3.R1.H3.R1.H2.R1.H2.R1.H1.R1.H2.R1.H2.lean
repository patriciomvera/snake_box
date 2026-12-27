import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1044920335097200652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925323) (lf 9002839848374808018958) (lf 1925323) (lf 1925323))) (node (node (lf 4899282953) (lf 11678277678) (lf 4899282953) (lf 4899282953)) (node (lf 62125695672361) (lf 13690847308) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007239381) (lf 1044926383417786406) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085497268139327664) (lf 9076545771971115532324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1946329107) (lf 13086867496) (lf 1946329107) (lf 1946329107)) (node (lf 135252279705750) (lf 1080958476085461032) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510321749) (lf 7674512142180183867400) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 8560118009296671146032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572064459407374) (lf 1080976071694614604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 7674512144379207122956) (lf 1990851) (lf 1990851)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 1062934733740933134) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057873069) (lf 972867689397911572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 14227767363) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 118759605100600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320661) (lf 891802890871013412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087519248530) (lf 1008900885470511148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 1080976068271767592) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 8707908134668730171440) (lf 8389566573) (lf 8389566573))) (node (node (lf 319523) (lf 1117009266760155220) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 1117004865827618892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 117659421818926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298487368) (lf 747682760361295894) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8855504637150434525356) (lf 1044953870738718740) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 7527046286976412385308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043093) (lf 118761215713360) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618513076) (lf 9002947946860493013028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825393685) (lf 1135014320159031342) (lf 3825393685) (lf 3825393685)) (node (lf 103366039781530) (lf 864785691690139692) (lf 103366039781530) (lf 103366039781530)) (node (lf 1826975) (lf 972878683709046792) (lf 1826975) (lf 1826975)) (node (lf 8121098305) (lf 936857579513495620) (lf 8121098305) (lf 8121098305))) (node (node (lf 1026915284114751620) (lf 1135039060579942512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 9298276037806919712880) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023655) (lf 972886380558991372) (lf 2023655) (lf 2023655)) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510351) (lf 112163071557696) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718232147) (lf 891802896575283236) (lf 7718232147) (lf 7718232147)) (node (lf 7584194641) (lf 7674674279463350894614) (lf 7584194641) (lf 7584194641))) (node (node (lf 783713206178758790) (lf 810734798842003486) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 7084360459103108497438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 7674476113383164837896) (lf 778323) (lf 778323)) (node (lf 16577880279) (lf 7674674288259443916838) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 1080969474624847936) (lf 33537050976269) (lf 33537050976269)) (node (lf 12684992669) (lf 7896107279136445759534) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 9002947965552190685254) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663433) (lf 131951865233436) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 1062934733338279944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803303) (lf 6493992582353198022670) (lf 136905372803303) (lf 136905372803303)) (lf 3260741)))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 15772000427) (lf 12885426216) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1107970729880502284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 972886380693209102) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960357789828) (lf 12886237248) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333678124) (lf 131955086458956) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098997070630109332) (lf 828759098861748272) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 7674638258362913259556) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 138549404860456) (lf 5704491029) (lf 5704491029)) (node (lf 35737953542185) (lf 864790088797028392) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 7674521149379438624776) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 936845484885573680) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999886538786652302) (lf 1135019267223158860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 9298077853035035983936) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 100948774286038799349235726) (lf 747682760227078164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 7674638249566820237332) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888517) (lf 15033172003) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 114359611818052) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 1062939679261229092) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 1116987273641484332) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 136347495546920) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 9002758780282980319240) (lf 1826911) (lf 1826911)) (node (lf 139104597278908) (lf 1044936275599589432) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 9150548943038434689100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1099008067021611172) (lf 972874285930905612) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078755400) (lf 891797948437413910) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974507) (lf 9076861015148939018260) (lf 1974507) (lf 1974507))) (node (node (lf 918828892453707914) (lf 918820090991370268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 7527172387765978988572) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622493385) (lf 1107999867945271376) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 153935386165268) (lf 954862087988478004) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094074909) (lf 9298059827641410191404) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 891787497708224520) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 1098987168514752580) (lf 3162371) (lf 3162371))) (node (node (lf 10846892702916925472774) (lf 86871887822876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119311039013063) (lf 698136016694919176) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959)) (lf 3277113))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11879702671) (lf 123158187999296) (lf 11879702671) (lf 11879702671)) (node (lf 16309215443) (lf 936838890701586468) (lf 16309215443) (lf 16309215443)) (node (lf 7584161841) (lf 8560226081394077073430) (lf 7584161841) (lf 7584161841))) (node (node (lf 95668115988614) (lf 86866653634590) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 918821190637289502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 5534662808028219293704) (lf 1827037) (lf 1827037)) (node (lf 2023639) (lf 9002839861568947552294) (lf 2023639) (lf 2023639))) (node (node (lf 10478164998020038606860) (lf 1116998268757762112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 954858784151945262) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1062968268442927112) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1044953874765250640) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 7674584203072756809742) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 14227767336) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 747682759824424974) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930605) (lf 7674521155976508391444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 14362001486) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907527) (lf 118759068229680) (lf 65427317907527) (lf 65427317907527)) (node (lf 1108019665060905138) (lf 9002803831672416895012) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119913) (lf 1135006070465789992) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241755165) (lf 6789140484234552836104) (lf 6241755165) (lf 6241755165)) (node (lf 136904835801273) (lf 972886382974910512) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15101075613) (lf 117653516173379) (lf 15101075613) (lf 15101075613)) (node (lf 97926090784102505085681668) (lf 9298167925027583557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 7674584201973245181964) (lf 7047258149) (lf 7047258149)) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 136350985551916) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322848423038629232654) (lf 891797948303196180) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091565) (lf 7674674278363839266836) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121270128132100) (lf 16107462768) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 134150821412932) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205973) (lf 972886382169604132) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838725143) (lf 864786790463569966) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 1117010363385823272) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 7674638242969750470664) (lf 6376054863) (lf 6376054863)) (node (lf 2015454) (lf 8560226100085774745656) (lf 2015454) (lf 2015454))) (node (node (lf 88255274378863047984037892) (lf 1117015863829921888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1008923970718318670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 828739301813977100) (lf 7047274535) (lf 7047274535)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 12080234548) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353737) (lf 1062934734277804054) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974447) (lf 7674584207470803320854) (lf 1974447) (lf 1974447))) (node (node (lf 25840603750411) (lf 963856087936163868) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 8855392004271011168284) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008925627905638600) (lf 1099005862830047336) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1684412239321022550) (lf 6789194543922755797030) (lf 1684412239321022550) (lf 1684412239321022550))) (node (node (lf 237595) (lf 1135006073083625524) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 9298077842039919706156) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 1062924286098440200) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 1098992666072973380) (lf 3293443) (lf 3293443))) (node (node (lf 11745419399) (lf 98966515908636) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125705) (lf 747682759421771784) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 9003056020057410568204) (lf 66528037642281) (lf 66528037642281)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 792729753094504590) (lf 112163608428616) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 46734814781461) (lf 1098968479434702884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 6789149506826970382372) (lf 16175177937) (lf 16175177937))) (node (node (lf 3422724115) (lf 1008893184392585246) (lf 3422724115) (lf 3422724115)) (node (lf 12416508055) (lf 963857187447881758) (lf 12416508055) (lf 12416508055)) (node (lf 1827027) (lf 6789041405042750504968) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1044953871946678310) (lf 8121147497) (lf 8121147497))) (node (node (lf 14832345229) (lf 1135014321366990912) (lf 14832345229) (lf 14832345229)) (node (lf 4362543153) (lf 9150449850652492824628) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 6051171644292049518604) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 1062977069904658536) (lf 3162383) (lf 3162383))) (node (node (lf 31338833158153) (lf 109961766567966) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465828) (lf 9002749776382260445198) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 16643981352) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 891797947900542990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630434348) (lf 6789140490831622602772) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476770955) (lf 13691805772) (lf 11476770955) (lf 11476770955)) (node (lf 131953275027628) (lf 16912449614) (lf 131953275027628) (lf 131953275027628)) (node (lf 12617996332616565440534) (lf 1107982275759226928) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528305913909) (lf 972878685588095012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 1135012667535654952) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 8707601867903835865096) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 9002947953457562779696) (lf 1024123) (lf 1024123))) (node (node (lf 123158188507292) (lf 138549404860494) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 7822338331533634011208) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 109962840309806) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 1062934734143586324) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1062930883168206868) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 16643981379) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 774704900767809564) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 118760544362566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 9076689887159191650340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429708439) (lf 1008901984982138926) (lf 14429708439) (lf 14429708439)) (node (lf 1548443) (lf 783720898397323308) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9002803816279254106120) (lf 1843423) (lf 1843423)) (node (lf 8389533793) (lf 1098997068683182136) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229502117) (lf 1117024657037197379) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298239993616737894484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908967) (lf 118756651597836) (lf 1908967) (lf 1908967)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 11142049619144025096206) (lf 131953475846196) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 131956429430988) (lf 792723704772952100) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067773902854) (lf 1134992876326379548) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996881045) (lf 1080950779504033822) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454554312) (lf 1108015261108060268) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 972874287675736102) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302683) (lf 954868685058244672) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 9298239971626505338924) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 8560181037701221892104) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 1108015258624950340) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 10469621788) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 891797947497889800) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 6051207674188580175886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 1597480) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 123158724870216) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544200348022960848916) (lf 91269867536422) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16174948529) (lf 972868789983297572) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 16577355927) (lf 900814488306286632) (lf 16577355927) (lf 16577355927)) (node (lf 1728667) (lf 972855593964519432) (lf 1728667) (lf 1728667)) (node (lf 8121131065) (lf 828759093023277104) (lf 8121131065) (lf 8121131065))) (node (node (lf 34636696838159) (lf 1135017070347386952) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559217) (lf 8855355988668131672116) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 8707502790911056789516) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 1108019663248212084) (lf 3408153) (lf 3408153))) (node (node (lf 57728186064937) (lf 117658348077086) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 891797947766325260) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 6789194530728616263694) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539277))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 3154468875) (lf 11543085096) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 1062926485121359884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925291) (lf 891790796243107854) (lf 1925291) (lf 1925291))) (node (node (lf 9740205152082650513412) (lf 11677491246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446957) (lf 116561923440716) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 1062940781927301158) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 6789194542823244169252) (lf 1990771) (lf 1990771))) (node (node (lf 3556941843) (lf 131952334995496) (lf 3556941843) (lf 3556941843)) (node (lf 135252279607446) (lf 1135001672419213352) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510321741) (lf 972858892499451912) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554777) (lf 8707691961886615994416) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671546511) (lf 1080976068271767619) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 9298239976024551850036) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 972858892767887372) (lf 1990819) (lf 1990819)) (lf 3440925))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 109962706092076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 1098963530759962638) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 8560027921910960783380) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 14228676692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748167) (lf 1044936279022436408) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320629) (lf 936838887815807012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087049461892) (lf 1080958479508570156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 1117004865827602472) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353229) (lf 972868788104249352) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 9076861030542101807152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 1117009263874179139) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1135019264605536332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8707610877302113878028) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 123156980039726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292552) (lf 792718756635082774) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298240007368015970476) (lf 1062968269248233492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907278172292) (lf 711654507528044572) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 783712102304301084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509769) (lf 1044949473161969744) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040563618382004) (lf 9076734923155465437220) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3825393673) (lf 864790088998453300) (lf 3825393673) (lf 3825393673)) (node (lf 4362575917) (lf 8855301941074556616748) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 8120967233) (lf 118760543928388) (lf 8120967233) (lf 8120967233))) (node (node (lf 1026919682161262724) (lf 1135043456478969976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 85221547401228) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892551) (lf 8560181039900245147660) (lf 1892551) (lf 1892551)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 11879702699) (lf 12885540928) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 891802894427799588) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 972878684648570902) (lf 7584194609) (lf 7584194609))) (node (node (lf 86871016292486) (lf 864780749256523806) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 7822230222052832739358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 972854494452875272) (lf 778315) (lf 778315)) (node (lf 2023667) (lf 972878685722312742) (lf 2023667) (lf 2023667))) (node (node (lf 51129237020685) (lf 1080969471201927232) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091053) (lf 9298059828740921819182) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 8707800026287440527368) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 1044953874094161990) (lf 3211529) (lf 3211529))) (node (node (lf 57727649128487) (lf 136349911810076) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 1098963530357309448) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 6789140487533087719438) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 13422362664) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 698139315632504846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 1044953870336065550) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 12885450816) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333678120) (lf 136353133035596) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098999269653364884) (lf 96767425675312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 972874287541518372) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941829) (lf 783720896249823267) (lf 3556941829) (lf 3556941829)) (node (lf 4362543157) (lf 918833285130780712) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 972859992011096072) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 118759067516976) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12953313437) (lf 1135019269370642508) (lf 12953313437) (lf 12953313437)) (node (lf 1728707) (lf 1080969471202017344) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 6789140486433576091660) (lf 7315726437) (lf 7315726437)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322785372643846045710) (lf 792718756500865044) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057823949) (lf 972874286467776532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217805837) (lf 15033720928) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 14496784452) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 1098968476817063972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080563219) (lf 1135001675037114412) (lf 2080563219) (lf 2080563219)) (node (lf 516147) (lf 138546787237928) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 6789194527430081380360) (lf 6510338135) (lf 6510338135)) (node (lf 139104060407996) (lf 1062950674377506872) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1351717) (lf 1080981565829988419) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 9150666036628746534988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 936833944711200790) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175161519) (lf 6493992586751244533782) (lf 16175161519) (lf 16175161519))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 7822338307344378200092) (lf 134702322573461) (lf 134702322573461)) (node (lf 136904298930389) (lf 127557845606504) (lf 136904298930389) (lf 136904298930389)) (node (lf 1684412239321120870) (lf 9003056033251550101540) (lf 1684412239321120870) (lf 1684412239321120870))) (node (node (lf 153935386165256) (lf 1080962874132160564) (lf 153935386165256) (lf 153935386165256)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 936823494653018120) (lf 15101321425) (lf 15101321425)) (node (lf 3187075) (lf 118761215098948) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 10469310492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 698139315229851656) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1044953870201847820) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3244417) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (node (lf 16309182611) (lf 118758262923300) (lf 16309182611) (lf 16309182611)) (node (lf 62129454063665) (lf 8707908120375079010326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783713206178758790) (lf 954849988058832926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416606375) (lf 8855355976573503766558) (lf 12416606375) (lf 12416606375)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 1044926379994939430) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 1116999922857476160) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 9150666020136072118318) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1108004264716713992) (lf 1925349) (lf 1925349)) (node (lf 3391755) (lf 1062968273274765392) (lf 3391755) (lf 3391755))) (node (node (lf 31339370061861) (lf 95668115193886) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 666609718919331852) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 972867688995258382) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 14362001448) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 792718756098211854) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 972859992816402452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 13690830883) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607917) (lf 15033172046) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1044931880975925296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 828752495953510436) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 864785697394393132) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639541) (lf 105558351282216) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 7674584199774221926408) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521933496) (lf 8560181059691454447664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12886196380) (lf 123156241842254) (lf 12886196380) (lf 12886196380)) (node (lf 97926681079912863791333380) (lf 9150666030031676768320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 972867688861040652) (lf 7315693637) (lf 7315693637)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 138550008840236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 936833944576983060) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 972878684514353172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797121271134789636) (lf 16107044931) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 136355548954736) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 135250333057092) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641205941) (lf 8560181053094384680996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 918841538044854318) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 1117024657037197352) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 972874285662470152) (lf 6376054815) (lf 6376054815)) (node (lf 8389599345) (lf 8707800052675719594040) (lf 8389599345) (lf 8389599345))) (node (node (lf 88255274414891845003001860) (lf 1135030262339436640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1117024657037197390) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 7674674273965792755724) (lf 7986798663) (lf 7986798663)) (lf 3506477))) (node (node (node (lf 1006706695) (lf 3309943) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 116560312827956) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898653896) (lf 1098963531296833558) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1925295) (lf 972867689532129302) (lf 1925295) (lf 1925295))) (node (node (lf 43433863536651) (lf 1008892084880957468) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973625493) (lf 9298113862040845713436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570708) (lf 1108013062084804712) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1684411689229664342) (lf 792724798446108710) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 253979) (lf 918839882200670272) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 1116987273641574444) (lf 12953559221) (lf 12953559221)) (node (lf 15101272273) (lf 1098953083654275080) (lf 15101272273) (lf 15101272273)) (node (lf 3326211) (lf 127557845188676) (lf 3326211) (lf 3326211))) (node (node (lf 15503581351) (lf 105563585773596) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 792718755695558664) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 9076861010750892507148) (lf 66527500509225) (lf 66527500509225)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 13422411848) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 1107975678689460260) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177905) (lf 747687702660694052) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570207763) (lf 1080950779504255006) (lf 5570207763) (lf 5570207763)) (node (lf 16577405095) (lf 1134993975838097438) (lf 16577405095) (lf 16577405095)) (node (lf 1827019) (lf 639585918440816648) (lf 1827019) (lf 1827019)) (node (lf 8121147449) (lf 8707908129171172032550) (lf 8121147449) (lf 8121147449))) (node (node (lf 121506572181645) (lf 918844280247222307) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568176) (lf 9298023803242437673012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 6789041407241773760524) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 1099005866923688040) (lf 3211535) (lf 3211535))) (node (node (lf 57728185999397) (lf 112160789856286) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053954476615417994) (lf 792718755963994124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 9076536752677232869390) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 16912449576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472298815628) (lf 936833944174329870) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 110016824881924623227781164) (lf 738671707312914452) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13624254603) (lf 1335374) (lf 13624254603) (lf 13624254603)) (node (lf 1080969475564880044) (lf 117661971955796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672278) (lf 101165472186424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 8560118002699601379364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283269) (lf 94568939372588) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308769138242388008) (lf 918844280247222312) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101304989) (lf 9002749773083725561864) (lf 15101304989) (lf 15101304989)) (node (lf 1007731) (lf 1044953872617766960) (lf 1007731) (lf 1007731))) (node (node (lf 15033958558) (lf 138546787237955) (lf 15033958558) (lf 15033958558)) (node (lf 47834058006599) (lf 1135017065582280776) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 6494001588452941152268) (lf 6778560549) (lf 6778560549)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1098963531162615828) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 972886381095862292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 16644595832) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 900805692213231644) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 972891879727824932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642887) (lf 1080959575597277230) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 8855220876281263800364) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 828737102790721544) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 8707908139066776682552) (lf 8389533761) (lf 8389533761))) (node (node (lf 125906229436549) (lf 1117024662070427760) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 9150666047623862812768) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044912086343778316) (lf 16577798375) (lf 16577798375)) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 11142112670088899674126) (lf 136351522422836) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 131956429430984) (lf 828752501791981604) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194665) (lf 972874286601994262) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961593105863866925062) (lf 774708756708950046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460757) (lf 1116979577059868702) (lf 134702859460757) (lf 134702859460757)) (node (lf 778333) (lf 1108015258960576620) (lf 778333) (lf 778333)) (node (lf 16712130775) (lf 8560081975002093977638) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269907) (lf 954868679756505152) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 8855301942174068244526) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 8707754990291166740488) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 972891882009526342) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 116558702215196) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 936833943771676680) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 675618013994729486) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 11544059948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 131954818023496) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 891803996086911014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 94568939094056) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 918828887084204072) (lf 16577257623) (lf 16577257623)) (node (lf 1663131) (lf 8559928836122088685576) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 7305739412282139934768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 112155421147203) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526449) (lf 9150503893848021368884) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 6051198665889813790732) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 9076861061328427384936) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128457) (lf 123155906297886) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 936833944040112140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941739) (lf 8560081961807954444302) (lf 1941739) (lf 1941739)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 11677319208) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1062934733606715404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 936826793187901454) (lf 15772246187) (lf 15772246187))) (node (node (lf 9195012228) (lf 13087653934) (lf 9195012228) (lf 9195012228)) (node (lf 11215908654132681343016) (lf 117661435084876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704738771093) (lf 1098969578946330662) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 792723698934480932) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 131954482479144) (lf 46731190509587) (lf 46731190509587)) (node (lf 135251876954262) (lf 954858784151683112) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389402717) (lf 9002677715489687502856) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 9002839867066505691184) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966579351) (lf 1080976073842098252) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 9298276004821570879540) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 6051207673089068548108) (lf 1597603) (lf 1597603)) (lf 3473693))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 112161729380396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104501263) (lf 1107970730014720014) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 6494001592850987663380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (node (lf 7717953587) (lf 123159664394326) (lf 7717953587) (lf 7717953587)) (node (lf 122610110881991) (lf 1062950677531951160) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 118758262210596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957683957892) (lf 1080971124496269356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261812) (lf 1135019264605519912) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832738461) (lf 8560036922513145774088) (lf 14832738461) (lf 14832738461)) (node (lf 139104597410012) (lf 891813885987291192) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 8855392030659290234956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 6789194529629104635916) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 131953073193006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540220488) (lf 828747553654112278) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 1098997066267262996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 774708756574732316) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 7822230220953321111580) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930391) (lf 1062963871671484496) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150688575524852891828) (lf 1044953871812460580) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825377289) (lf 918833285130903604) (lf 3825377289) (lf 3825377289)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 8707691939896383438856) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7584096321) (lf 1044943972181000260) (lf 7584096321) (lf 7584096321))) (node (node (lf 8412526040113556504708) (lf 1135043453861691459) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 90170356359204) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892519) (lf 8707754992490189996044) (lf 1892519) (lf 1892519)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 116561118134336) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 936838887815544859) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 118757322686486) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95667109314694) (lf 864777994370547742) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 8855247890182446678046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 680011) (lf 8559919828922833928200) (lf 680011) (lf 680011)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164980977407000588) (lf 1080971125838446656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 8855355985369596788782) (lf 16980091037) (lf 16980091037)) (node (lf 942115) (lf 9002947931467330224136) (lf 942115) (lf 942115)) (node (lf 3227913) (lf 1062968272603676742) (lf 3227913) (lf 3227913))) (node (node (lf 31338833174537) (lf 138548935098396) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1107970729612066824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 738668408778031118) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 13690830888) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 698140415144149006) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564993069) (lf 9076861011850404134926) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13422895238) (lf 13087801408) (lf 13422895238) (lf 13422895238)) (node (lf 106114751783085) (lf 138552156323916) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269854716052) (lf 891809493645049904) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577880275) (lf 8560081973902582349860) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 783720904101576748) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023605) (lf 954862082686615592) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 136905641238713) (lf 1044931877553078320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100797085) (lf 116553870327875) (lf 15100797085) (lf 15100797085)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 738667309266403340) (lf 7852597349) (lf 7852597349)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 123156845821996) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423588720623630) (lf 828747553519894548) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057823917) (lf 8560081965106489327636) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 15033172035) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466515) (lf 131956428636256) (lf 1466515) (lf 1466515)) (node (lf 135804116164807) (lf 127553751547972) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 1107975676206022692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838659603) (lf 1135014320024813612) (lf 5838659603) (lf 5838659603)) (node (lf 516139) (lf 1117009263874179112) (lf 516139) (lf 516139)) (node (lf 6510338127) (lf 792708305771692040) (lf 6510338127) (lf 6510338127)) (node (lf 1139544861982818492) (lf 1098979471933341752) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 29140078370853) (lf 1117010363385823299) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 9298239989218691383372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 8707655913298387664908) (lf 7986815079) (lf 7986815079)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (node (lf 132505178579145) (lf 118757658902550) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974503) (lf 738672806824542230) (lf 1974503) (lf 1974503))) (node (node (lf 918828892453707908) (lf 85767142006812) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447589) (lf 1116978477548552220) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762026697) (lf 129756868862060) (lf 136903762026697) (lf 136903762026697)) (node (lf 1684412239321120854) (lf 9076843009546522525732) (lf 1684412239321120854) (lf 1684412239321120854))) (node (node (lf 153935386148872) (lf 1116991674574110772) (lf 153935386148872) (lf 153935386148872)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 118756383162376) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 1044949469739221060) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 94568469331996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614601) (lf 698140414741495816) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738601) (lf 1062968268711362572) (lf 66527500738601) (lf 66527500738601)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 136352327729216) (lf 11745452175) (lf 11745452175)) (node (lf 8929188018558074372242) (lf 1044925283906158628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7583965233) (lf 9076861016248450646038) (lf 7583965233) (lf 7583965233))) (node (node (lf 1204243) (lf 963857187447791646) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 9150503881753393463326) (lf 12416606359) (lf 12416606359)) (node (lf 1810635) (lf 6124958618387998687240) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 8560181054193896308774) (lf 8121147509) (lf 8121147509))) (node (node (lf 10537312397) (lf 1135012670153392192) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 8707908152260916215888) (lf 3195149) (lf 3195149))) (node (node (lf 26940786647049) (lf 98966650126366) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 698140415009931276) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803273) (lf 8560027918612425900046) (lf 136905372803273) (lf 136905372803273)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 15033172008) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027697804) (lf 828747553117241358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792429645) (lf 6125057704176870785044) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 80396297311661228071944203) (lf 13691543628) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105564995961004) (lf 16107044942) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 1062946279485440048) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 7305739405685070168100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543145) (lf 1080969471201902632) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 972867688592605192) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521802424) (lf 8560226095687728234544) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15033680028) (lf 131948912164931) (lf 15033680028) (lf 15033680028)) (node (lf 97926681115941660810297348) (lf 9298239982621621616704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605)) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 118757658886164) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 9002839851673342902292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049483) (lf 16107724912) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 936857584546742342) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641074869) (lf 8707755005684329529380) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429642899) (lf 107214061289518) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 1135039055815114792) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 8560081958509419560968) (lf 6375989279) (lf 6375989279)) (node (lf 8389599329) (lf 1044953873154637880) (lf 8389599329) (lf 8389599329))) (node (node (lf 88255274414894044026257412) (lf 1135030259721961539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 9150548947436481200212) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 8560117989505461846028) (lf 7986798631) (lf 7986798631)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3342711) (lf 1543577607) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 117659824472116) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329734856) (lf 1107970730551590934) (lf 123159329734856) (lf 123159329734856)) (node (lf 1892527) (lf 8560027923010472411158) (lf 1892527) (lf 1892527))) (node (node (lf 43433863667727) (lf 1080949679992627228) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 774706000279437342) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117012018962530504) (lf 1099008061853302892) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16712130803) (lf 7305703377987562766374) (lf 16712130803) (lf 16712130803))) (node (node (lf 221195) (lf 105564055650368) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 1135001672419491884) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 7674737322161552801800) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 129756868476996) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 109961632350236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668971721) (lf 828747552714588168) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 6051198666989325418510) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365801) (lf 116561655005256) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 792724804284579878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 7305658340891777351716) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 1116979577060089886) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 783720896249823272) (lf 16577405079) (lf 16577405079)) (node (lf 1826971) (lf 7305550239107557474312) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 9003056034351061729318) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8117414155484147122316) (lf 918844288233209928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 7527172400960118521908) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 7305550241306580729868) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1108013066178445416) (lf 3244303) (lf 3244303))) (node (node (lf 57727112224777) (lf 10603839518) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 828747552983023628) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 6494001589552452780046) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139599) (lf 118757658837006) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091627) (lf 7305649324896429572116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685166) (lf 123159530176596) (lf 131954281685166) (lf 131954281685166)) (node (lf 12618104419007622332438) (lf 891813891691561016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 112434528969722038816768052) (lf 8707691955289546227748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 94563235029036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 1080973869248479272) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 6494001586253917896712) (lf 14832804045) (lf 14832804045)) (node (lf 1007723) (lf 1098997068146311216) (lf 1007723) (lf 1007723))) (node (node (lf 15033958556) (lf 963886874261880899) (lf 15033958556) (lf 15033958556)) (node (lf 56630687948871) (lf 9298113886230101524552) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 7305658327697637818380) (lf 15906709733) (lf 15906709733)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 11677581358) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1107970730417373204) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 9002902902068126203924) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 918820090991149084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509781) (lf 1062958374113345606) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 8560226089090658467876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191810515078) (lf 1135002774548742190) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 7305739390291907379208) (lf 1827031) (lf 1827031)) (node (lf 8389402689) (lf 9003056044246666379320) (lf 8389402689) (lf 8389402689))) (node (node (lf 810742502000967812) (lf 1135039058432458864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 9298240000213807661152) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1062926485121695756) (lf 15638257863) (lf 15638257863)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 138550545711156) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1728595) (lf 90170355908644) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 8560081966206000955414) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961593105864873598982) (lf 878296495940796446) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 1134993975837786142) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 6493884492663606050824) (lf 761939) (lf 761939)) (node (lf 2040055) (lf 8707655927592038826022) (lf 2040055) (lf 2040055))) (node (node (lf 1269899) (lf 963875879145463872) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 9150449847353957941294) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 9002902895471056437256) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 117658213859356) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 118757658787848) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 108807751488355205487591464) (lf 7305586271203111387150) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 136352864600136) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771155) (lf 936839992360697894) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057856689) (lf 8707610890496253411364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161436819) (lf 105564055535656) (lf 14161436819) (lf 14161436819)) (node (lf 101167016493206) (lf 94563234840616) (lf 101167016493206) (lf 101167016493206)) (node (lf 999920077649821850) (lf 8707502788712033533960) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8121032761) (lf 7674674293757002055728) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613777399830) (lf 954875276826345539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115490054320) (lf 1116991671688085556) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925315) (lf 666609715228344332) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 9076897092324469669996) (lf 3490073) (lf 3490073))) (node (node (lf 57728185999369) (lf 131951999451166) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 118757658820620) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 972878684111699982) (lf 15906726091) (lf 15906726091)) (lf 3408207))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 12080021544) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1098963530625744908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7674737325460087685134) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 13087703092) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124826914795126824) (lf 123158993305676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 990910679573217428) (lf 1107976778201088038) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577896691) (lf 7305703376888051138596) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 136352529055784) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 1080959575597105192) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 7305586267904576503816) (lf 6510321693) (lf 6510321693)) (node (lf 136905775456441) (lf 891809487940780080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579343) (lf 1117004865827602499) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 6125057699778824273932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 11543363628) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322848423588720623686) (lf 738675560972320788) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 130307900154029) (lf 9002758786880050085908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 24740957888523) (lf 14362894422) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482931) (lf 131955757547606) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 108862053597252) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1044925280483311652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087519248516) (lf 1116987276527599660) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499755) (lf 131948912164904) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 8707610875103090622472) (lf 16980353181) (lf 16980353181)) (node (lf 139104597409980) (lf 936849882932084792) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1400995) (lf 1135023662652096579) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 8855401037858544992332) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 792710504794947596) (lf 16443547813) (lf 16443547813)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 136351119769646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078771784) (lf 85222218039318) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007367613317292) (lf 9003056024455457079316) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 864776894858919964) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 9297969746852769595420) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 1098992668690514000) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040562678857908) (lf 1062968270321975332) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261038683465875464) (lf 98961281540148) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 9002839845076273135624) (lf 123710025179345) (lf 123710025179345)) (node (lf 1729448235124916288) (lf 1062958370958917700) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 972891878117212172) (lf 16577781959) (lf 16577781959)) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 117660629778496) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 936838892849070116) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 1062931982679834646) (lf 7584161873) (lf 7584161873))) (node (node (lf 95668115988618) (lf 918821190502998046) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 8707493781512778776584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023655) (lf 8707691956389057855526) (lf 2023655) (lf 2023655))) (node (node (lf 10478164998020038606868) (lf 1116998271643877440) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808193998979228) (lf 9298077843139431333934) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106994141370981130044981282) (lf 1044953869933412360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 9076861042636729712710) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999399) (lf 10603528222) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874766045320) (lf 698136016963354636) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803301) (lf 7305649321597894688782) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 639016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 738675560569667598) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 6051207677487115059220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13422895236) (lf 13422362691) (lf 13422895236) (lf 13422895236)) (node (lf 132503030849709) (lf 14227767374) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 936845489918836784) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 8707655926492527198244) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 1116991671687872552) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 6493992579054663139336) (lf 8389369933) (lf 8389369933)) (node (lf 136905641107641) (lf 7674737344151785357360) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15101075615) (lf 117653516173347) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115943860034904130) (lf 9150593972437638709312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 7305649320498383061004) (lf 7047258181) (lf 7047258181)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423588720590862) (lf 85222083821588) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104396091597) (lf 9002803822876323872788) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797112474035109892) (lf 15033983072) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1990835) (lf 136354475212896) (lf 1990835) (lf 1990835)) (node (lf 135804116164759) (lf 129752774836292) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 7674737337554715590692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080563207) (lf 864786796906020910) (lf 2080563207) (lf 2080563207)) (node (lf 1007679) (lf 1135023662652096552) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 7305703361494888349704) (lf 6510338079) (lf 6510338079)) (node (lf 2023647) (lf 7674737348549831868472) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044227608610) (lf 1135024762163740739) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 9298276018015710412876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 9002803818478277361676) (lf 7047274567) (lf 7047274567)) (lf 3391789))) (node (node (node (lf 738671712145571973) (lf 3162487) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941189316623) (lf 112162266251316) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353741) (lf 1044920335768289302) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175128751) (lf 7305649325995941199894) (lf 16175128751) (lf 16175128751))) (node (node (lf 1171471) (lf 954848888547205148) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1134992876326469660) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930377) (lf 1062977065811017832) (lf 136904298930377) (lf 136904298930377)) (node (lf 13798705064518622167126) (lf 9076861023945032040484) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1269787) (lf 1116991671687995444) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9150503889449974857772) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 1044909887320522760) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 1062963868517138500) (lf 3219847) (lf 3219847))) (node (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 738675560167014408) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 11745419407) (lf 138551351017536) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 6494001601647080685604) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 1543675923) (lf 1543675923)) (node (lf 16577405107) (lf 9298077834343338311710) (lf 16577405107) (lf 16577405107)) (node (lf 1810587) (lf 6493893499862860808200) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 8560226090190170095654) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861589) (lf 1135012667535679552) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9076861008551869251592) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 9076861048134287851600) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128485) (lf 105563719991326) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 8707601871202370748430) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 16107044904) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 85221681168398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 6493992585651732906004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 13690830915) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564880044) (lf 16643981390) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672326) (lf 1098975076504469552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867061) (lf 7674674287159932289060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705081) (lf 1116998268757737512) (lf 8120705081) (lf 8120705081)) (node (lf 15101305037) (lf 8560027915313891016712) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 8707800048277673082928) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123158188507292) (lf 136347495546947) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943859833552900) (lf 9298276011418640646208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 105564793733166) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 1044920335634071572) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 118757188468756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 16644333688) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 138555109113976) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 118760544624710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 9002902910864219226148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 963865983540813870) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 1135043453861691432) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 8707655911099364409352) (lf 15101321431) (lf 15101321431)) (node (lf 8389599297) (lf 1062968271664152632) (lf 8389599297) (lf 8389599297))) (node (node (lf 99517413499013) (lf 1117024659922944112) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 9150666041026793046100) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 11142112670088899674150) (lf 123157382692916) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 131955422757064) (lf 747687708499165220) (lf 131955422757064) (lf 131955422757064)) (node (lf 131957100691630) (lf 8707601875600417259542) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 9961448981879698046982) (lf 1116978477548462108) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 783713199668396062) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570696) (lf 1108015258624950299) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130803) (lf 7674638259462424887334) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286299) (lf 105558351306816) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 9150666019036560490540) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 972886380290555912) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 1062977062656868420) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 112160655638556) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 85221278515208) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 9002677718788222386190) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 1335336) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 117661166649416) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 828753601303609382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175145137) (lf 7674593222366639472676) (lf 16175145137) (lf 16175145137))) (node (node (lf 12013707411) (lf 1134996726899245086) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 864785690750451752) (lf 12013854871) (lf 12013854871)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 9076861025044543668262) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 1080973874818842696) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 7822338320538517733428) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 972855594232954892) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 1108015265201700972) (lf 3375385) (lf 3375385))) (node (node (lf 31339370061833) (lf 116558836432926) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921925) (lf 85221546950668) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465800) (lf 8560036925811680657422) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 98967589650476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 1044920335231418382) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 7674584206371291693076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685164) (lf 131955623329876) (lf 131954281685164) (lf 131954281685164)) (node (lf 12618104422856248573974) (lf 936849887965347896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 9002839860469435924516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954848892909928580) (lf 107213927071788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622837) (lf 1117002666804314152) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 6789149491433807593480) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1108004267401068592) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1080980466318344259) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 1080976068271784012) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 972868788372684812) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 116559910174766) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 738675561106538518) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 9002947938064399990804) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 7379472334386467536924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441764553) (lf 1098987171132375110) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298276040563618513108) (lf 8707800041680603316260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1543675913) (lf 1135002771931029550) (lf 1543675913) (lf 1543675913)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 7674674271766769500168) (lf 14967038111) (lf 14967038111)) (node (lf 8121098337) (lf 9076861034940148318264) (lf 8121098337) (lf 8121098337))) (node (node (lf 1026919682631049378) (lf 1135039055815114819) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7674737324360576057356) (lf 15638257831) (lf 15638257831)) (lf 3244337))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 97318524510375) (lf 109964048269376) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 891802890870751259) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 8707655918795945803798) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938911367) (lf 783713201077731358) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 630578719186059272) (lf 761931) (lf 761931)) (node (lf 16712130775) (lf 9002803832771928522790) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 9298023799943902789678) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 972891877848776712) (lf 827427) (lf 827427)) (node (lf 3383707) (lf 8707800060372300988486) (lf 3383707) (lf 3383707))) (node (node (lf 31339370061863) (lf 123155772080156) (lf 31339370061863) (lf 31339370061863)) (node (lf 972891882211819656) (lf 1044920334828765192) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 108807751488355205353373736) (lf 6125057700878335901710) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973))) (node (node (node (lf 2751537159) (lf 13087637548) (lf 2751537159) (lf 2751537159)) (node (lf 35737416605737) (lf 138551887888456) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 118758397141030) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057660081) (lf 9002758795676143108132) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 112163272884264) (lf 1220629) (lf 1220629)) (node (lf 135252279705766) (lf 954857684640038952) (lf 135252279705766) (lf 135252279705766)) (node (lf 1810525) (lf 9002650693891923230728) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 972878686393401392) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399822) (lf 963882476215304259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 1135006070466002996) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 7305577262904345001996) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 118756652048396) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8560117990604973473806) (lf 15906726059) (lf 15906726059)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p30537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39441798ec320be1fa442e87dd070241b409f8e1f215a3a8c633839307ea10046c8804902da049c08f8f8b0042032a864c1e503ee39dc8448e88a18f19bc2de90c58b3a17c2861c5fb0c8143061798e96a17f17ec32b50bd8cde16e432b50bb8e223aea85cc7d110aa1b2a85bc59d0cde17c2855c67d21551dae343876aa16b19bc32b50b3a12639da379cebd0de642a475d50b18f021e32368c20d06811b3636885610d9942be0d085b5039942a62de9099870e0f3c1d646f39d5e0e0402c8ebb20da020c3b487670fa220943f787ab212639dc3798e9705e60bc4761905f1ca11bce75e86f320f91dae85686c48de7016483680830ece20943d590931cee426417d86f2812302446f440958ed60252379c6f31d85426602c906d01061da43e888550fde0e0484c8e7721523b0c2d9905f074a394424790af0e163b0434286caa15f0bc474b805920da020c3b1885d0fba0e040a28e1f2072422474490ad09a6063c1b88a6ca15b11bc1ca8ea2a1570dc474450a9a13239dc17d8e5105e6050c74b50a790c620a42a250a586e20a2a851d06d2143020c84fc767104a1eac849509d8a821cc284dc767104a1eac0e650998b6e068402c9097839a423e84787a2a12b093c0e55093834216dc0e65091849a03aa847c85b0ec241c2846c57b0cad422e0b68049019942261338fdca10f41ec842c6f71d81420e11b82290681420617a9072a0ff3e9c3f4507d8286394283dc00f003641e624282d7024541de41287aaa0eb13cc20850738de23b0a838d06d010541be2ed884d200a20da836c0351d4541ae03c8fbaa05f01240b6902ea0d30ecc833c5db20cb163c751506386f6064a830c033005e364282fc5b3092a0e920c2c185207141764128766a0b7167c38585f4a0b3016c049800c9ff3067c7fc504f8342413a82bc1a1049e072c06b90558f4e1dd64288774a0a712a41d75051801e04f2827c5b100c20732826c3870751412e1ed808c85d301cc1d642e585d20cd41725049894e0ea2823c4e90e61411602180850032031a184c3090d851b1e0d1804b03791b0e18c831516e1191e07a811c8adb1b1c2b686c28c87191c2b58642a087112c28b841a8f6321243d850418b5e176a81fc20104b540f604b80c2a0770bbc1a0503981ea04f2705c6fd1c1540de3e888408363067c01c8219036140d607a8122a0671a1c36250318486092c10380c4a05f025c062502d82ba055c062446588ca1a42815c09701c540a60d382070055404602c9010a04f00742c350258b6e21361c083a2812302440724847908e2132811c2a70681408619c833f0481407e0d285c50b0d3bb602b80591dd940760748760a0370ef480450198b8a01ac0ea5017849e28f280ad01514ba1a5452950158d2e1a64551479981061e6442e87628f7f21443df500f81d220da3ddc85b0f754026804900f0105404e8028800a0230e041d180830fce403e42d8760a01b0814138500b883e29ca405c859101540260d087a30399215e2dc85f08eaf1d5c42b500786fe0e4a802c85b0fcd400e27784fb082540060cf81b09fff01a40434ffd84e2195a7fdc37f0b1e0f041c946898d1213f27fcc2b50b2200f40d946bb8d761ca2066c0f5023d0326064801101993fde28e84129feb14f437487309fe7054c1b680d502fd3fc636a87308d6f1adc3528586881714e439885c106b2146439585fb0241101e20384df08153fbe24d8fed9f461e3a7f5c5230e550486394872b0d0e168c2c3400b8242004c0934005801600141fe80ae811f068c02385a705aa070a046c08f001e02323a7c00d0e9e1d327f4c60107e512d603b84b49fcf1b5439884f10d211dee42c877a896b0e1c25a85c707613f962d085f29fc716440d847a1870e1e827f0c16f02393f7e2a181989fbb06942df81d49fb70d5c0ca4fd98d9e156c2ed4fd78b3e17c27eac183027a00840714fd38336146c0c94fd1855e0d027e7c2a705fd3f360c180e1004204f23e4c8470f913f2e7e388389f9320943f140018dea00027e3c85d0f313f161e58fc38b7a3ef23d0c4a907920eba07bc0f706811d563aa87a0814705740514fc184be0d021d5c38707553ef61c383ac9f770e1c7de478b9f761e2a214c4291f7f1d643c84fbd8b920eb27ddc869104d3ee608b811300553ede28e84869f6b0e1c1d84fb3870e17241d84fb18a2e112c2094faf8fbe1dbe428876e8ff721a43fd484590a221127d6c6870d7d3eae28b84129f5314641af872a9f4f21743ee4fa5904e203e434880e8fff1e0441447598eb21ffa3d7c8630f5d3e8e3ab88129f431f8c412879e80131f1442c878280030024000858f0726176c7cfc7dd10ba20e2432c15902ba038a2fcc5fb0c7d17de2fb85690bf11d6e3ad88649f3b069c0d483409f3708141234f9986c618ec3964f9780de038a7cac7d50f03218c3c047c390c61f0a7c9c389071613f27c8c45f09353e3e1628f889f1b0e1c2e1807707593e2e1538f89840a0d6c1a04f8782a2144c0b3483194e603544f8475f8ebe203c24d47d78f2e03a642d87a281cf039c00c80e88ebb1d743eb474b8e9620c42b347b790921eda3dac8690f69218643188609f0b019c07147d38fa63e0e434878a8f2720bc3c9478786b6090a3adc75b0f0d3e0651880ab15153dfe1f7841097432e845d5843717652e8621e843f1741) (ReplayFast.packedGroup 6 0x42ec73b9037091e431c1d2511da242387a81bd1231d2e3abc0488d13077e16bc0fd912d1ca240dc70f803105ea3b0c88e86690de21772899c58d0dde410288ec05901220efc88e51318122420458f50379d5e344c04885cb07c202440fd9036a247344c04881fb0dfa286285dd1231d2e42ec897c2f11ca142ee0488eaf1a2601642e5813f1c3e0f8485d512d9d5e344c04881fb2257172c09f8e1f07c240da894d08b224f418404151239d5e024468983bf03f6172c1f09122a24b19a4048512381221bf458f422f845e0d02890c0310105447e01a8091223b07ec88cc83f222720943b38082a1ef01e47d950ad812216b4751837f076612148568ec10fc61bbc412883f20d143ce3908bc0a177024475781fb206e41b40488eaf0b5e0e041df848f074a1f9c42d876103f6020a81bc091077e0e0426a846f218212147518ec10dee00d41ca8ebd9f3e4102258c0910b5a1bc483443ad8ed240dc2ec43a9a06e1da2048d1191d7a42ec75e90f70b7a0e1c04883b307520eb468943a9a2263af404883b30752078487944ad896212b288dc767050e20943e0505380ee414a88bc47f09f944562de838722350ea675d91130342015c88b8ec30b6a07343d687d110aa02441d98ebd21ee16f488c8387222a01dc728813f1c3e41ec76086850dda0ea43675117a22e3aea1d4c48f0751445e75e90f70b7a0e1c88b8090a2273af487b85bd070e02441d991131ced446687b8ebd0b7a02441d9838722320eb603683aca2370ecc1d651199d2e344c87b911500ee41f288bc3b32091445687b809107663f0c75e511380f20eb2888c6770be5441e1b78192a1ef441c87b510f87660232421c85d108544362cb84750d39442e0bb813c8ee3216c3b847bb83421eea884c54306de066a883ceaf01220ee47515105830604f2881c0652125435600890d4a1eb0ecc2fa47cb90d21f2c19950a39ca2182674b80df8286344a048cebd0122037c30490bb00e637a40368d1300f239dc028801f1d760f3c85190f39d1219dc2fb50a3879e16f40f090710ece20943d582c70b6a4124761460980da344c03b860881bf3af487980dea12f1c845a840df9d7a024485190bb01bd42561318340a11f15cc2f840df9d7a344c8368091214643d473b8eaf0b6e037c8478e8900a2319c1bd8325054e425416783410cee098c14e50958b6e06841c08e1f212a073c3d2885d0fba16e433b85f10b123a8c84b8394a12b09342dc86770be20a5c2cf835b05cd423e0378de900a2078484782c78342078484a40df9a263944851813f1c3e41b487a807b1d5e39dc02890a103c23a241bd8325058e428c1bd832518ce037a880c1a105de0c740e7824d0529037e87f80df04c2064c1ae8340a1ff19dc14e50978b3e425c75150f59a263aec03a8e5121463abc028813f1c3e41ec87f8ec107020bcc76185b320be1a1487a50ff892a0bcc76150a3a1e63abc6898e9700a2182403a8e7703ca428a87ec59d0bf643ee3378640a15b430485644eb870e16f41e983ac891b121426c4489891213ac24650f9808a021a048c09121ef344c8798ebca1eb1fb441288530dda1b3a879c08d07b63aea878c84d01b61dd43f550ef8ad6195a876c5bb0be143ae0228084a1d317c43258586a1cf010c04247bb83960a2c3dd87a2a1cb167c2fa50e3866e09c2870c043010d437e2af855703992d5e3f68b570d9d430624290c0a1bb0b5c24286c4a19f0dec8678325059e0b1c1a050db82da0312177c2ef210543660b68192a0a716f41c383cf20a543560c180e29fbb09947ee50cb8aee15e401550c98702417c863d09320ef41dc3f644ad895a13f285cc7a510ba1f740a181451ca2387c07a804902da42b408f5099849a039284bc4751d81182683e8e968abb05b402480c481233af4048855d0c12432484c4609a16e18222aec55f0aae157484b8e76a1333a5c38690c0a12f015c84b455d8b7e157475790991d75157602c90c71d861574375855b0aae41b404190b90ed1431e865855ca1571b542c346f38d160d022aec609218e16e475790ab00b2182483680830aba435473b455d9d8601642ae906d01061da43e887ef20be39443b388250f8218242c481a505e21bcc74b50d79bd2051470f8183207142ae8558eaea1ab157c2ab8767104a1eac0e5824d216719bc85f50ab80b2182483680830ece20943d587c1215642ca860cec10b2e3a8a855d0c1034a1624379c5f103aa196433e90ab049a0a2c74446099d7e164c75140919d7a1bcc3048090a1971c1475d4091812242de2dc90b6a1530dec14e46d38b660e0482f84950fda1b4c5abc82510a520ce254907c8c1b1f8c41288530d95024675d90a90122182675d871121923a5a048ceaf21923a5c2dc8ebf219639dc0f08e891d7e41b48658e770b6e068402c809121aa15ac2cf8ea30c121f8c41287ab0c1918267618ec10d0a39dc2db81a107020e4c3048567106621743d2860d839e093433b86568c133b047618ebf0c12183430586770dda2f045ab83630e4d435633b85f0a1a7025c0724091a0da16dc0d080590702319c17a82ef1ca204fc70f837b064a0b3c1a090cf1b223a8c20083930fc61f6c412885b0f561d243f381cf074a0934096800d20b20242868c0e51bd1433e024816d013208a406150cd82da047a865c059070206942df82f103aa)) (q (ReplayFast.packedGroup 6 0x406242ac2f31d863abc1c0905f225d1d1e74b81411ca21d1c42a8e888e8f3a5c0488eaf0b5e0e046348c6503f20dc433485dd1d4620e441b883b0b1e00fc42e885b10a21f743f3886b072a0e4c1d283a308e611c41f5853109ce206c8538746a15b0edc75150a38fa21eb284dc1e70d953afe3398ebea0fb0bac1a05071a0ca02442d781e70bb620dc834c85b0f46440a832d0650121419e03380851fb300440724d1381a63f62420c3b118ce0fd42008d131b21130604885af10821302824d00f0bb140de33485d89fb3019c6f44b57812216bc1c087090e1e3b0c7608685092a2d5c82f460d8d0a16342d78381007e11d43068394902717042fd8586893700fc1c087a50f5a21743e887dd0fde0e4c1ca83a5074611cc238853107d6139c409849a9fab403c2ed4d13a106411242ac3b100d2214e0d282670b8a0752366c0691fa9130689285d887630244689885503fa3a5c89a8ebb1a26024442a81fd1d2e0ec47448c6703d239dc36680790b922c7c1ba82f11ca20e1c09f8e1f02de0b3c0058325098213341d746cd9a26024475785af07020efc7ec848f074a1fb441288531a26024442a81fd1d2e07a473b82f31d8642ec3664fd98122344c42a81e91cee07f474b82f11ca23abc0488d13077e21540fe8e9703d239dc1798ec3092a172c1f08a76966302740724b1f834a07541758fc0824f0b3c0b7812690ab344c048913101bd213e2e39048906701e47de480990521d9e43188088d9f3e541b940df81be3aea255c0771f65061611d829e81bf0ec47448d130122319c06f8185091e129425384a91d86394402a81431d2e12ac4198e77034a01e42e481d505d6099409f8fc10312387c1ba816f032512ae048818501be129c83941859a2612ac89a84ab1a2602440c28e510d9e213c3b38ec30b5a447404882f11cee06840e687ad0fa221042ed90690b1a4304760870f09a9213e04890730ecf061472882f509551b3e04887670d9e209473b87ab0d951bd61bf8394830b024437a8e770b62413c3d687d11082419c30486f51cee344c255813f1c3e061475180910b62163c42785da830b02442d88ea306fe163c01a81850bb2213e41b87e390b61e8c8274185812206143b5c7e3104a1eac82741858e12024437b8ec105ae061237acd130956037c1c383b11d12319c0d280790b920ebc0ea813f05e60bac7e08ea31c3e3b0c01a816f215a0b3c00546cf81be0ec474481a500f2172413381d48957344c74b84ab00a2015402990d71ca112ae74b80df2146170c06f80770d9e3b0c25583871a260ebc0a28e1f1d4600d485691288d9f344c367805700aa39dc17d8e508d9f12ac68980910286394475182fb06fe163c01a8e77224e06842d890b9039912ae06f83871a2602443b484ab0fa2014402b8055108239dc72885c9075e0bec76185ad0dea41a2255c767104a1eac3b487d11082037c1c38091223e1b2c73b80790b9212ac1d78ec30b5a41a2365c1a10b620732255c6cf01bd0616048876b0b46196c75f40df9a26024475783810b5e01640c2848f074a1fb4412883f095602448398d131d5e016406f80910b5e0e040c2848f074a1fb441287ab05e639dc23fc1a10399061675781851a2601648384185830a39dc0d08eaf1a26016423f41859d5e037c0c2912e8c1342ec7614185830a3b0c75780df1a2601641c0809120be12543f68825107e44cc760870f0de22cc20c2ceaf01be0bd40c2455b849a434a0c2ceaf01be39443848d132256024206fc1851cee344c02c855b1d2e061473b80df1ca2344c0a2911f1c3e016404891030f5a1f44420912720824304845455b834211fe04885af2135061674b8d1300b202442d78381030a123c1d287ed104a20fc23f8ec30dea12ae832904088ff344c0c28e97095641f20c2ce971a2601641d88e890122319c3048e5100ea0bec76186f50ab61f443b481451c3e061417b91270092420c0b6908b0186120c23f91208ab702442d7884110aa41042ad86ca906716c40d081cd0f5a1f4442088551fb11b3e2e38387224512c628a85548763344c04881fb1d7640dc1c384b10dd60ec4384870f226a3b0c76086690b5a163434285d7106e216c3d1884f163e170c41983af091e1b3a419c3b3218d0ec681b8ebb1a263a5c4198e97206e0e1c68981431ca201dc2e183b08963344c04884b122630f147514b1f812201e40398e77225a37a2258cd13163e387c0a28e97226a00c404881fb027e394489882f51d86020c3b487d1108212c2891c079076141b627388139026216440e4b1fa06e3aec689809103f641b425384a91d8639442d6805521762c7c8639068a1771bc4048506d9d76448c74b90371a2602440fd906d1ca20bc417a8e771d8606842d88057039a1eb43e888410962135458f84850dde3b02258c09103f612c2836c05521ee39dc2e1809103f641b404180910b621d9c41287ab20c242ea89ac05700aa44bc73b512d8b620b1a890c09b09f9447e37e8090a0c301cc7da50379d76344c757903720c201643848ec301220efc0fd870f1d8244cc863d11f1d4542ee1638de8a0c3344c74b81451d76344c75790371d2e050c72886eb00b202441df85af03f6387c85d908b20c2020c3b487d1108219a42ee50bb80b202441df81fb21823a8c88f9040a06f344c757805901220efc2d7838103f6) (ReplayFast.packedGroup 6 0x415623f90770749409633385d49093024c424501b849e072a80cc1411c413fe62d885b71d653fce2dd87070be93fa6035808890c7218c74d8e7103c63a0a7f1cfe31bd13f962ab90069b0b00ec2d78de920fe0e921cac03b1bd216bc1ca4c6380d6214a62fcd851caa393c72685af083e017c01d83951bd1177e40287de8bbb177c2ab85dc8ee716340e6460d80da0eaa210c5410311107629c855481470fc4051425398c213f2128c3fd200d058e3b987751f4e1fac0b0d0070aae2132079c66f0be503c60fc8eae800b107c20e84211d66317c6318d8f1d42387473a809306fe37a40d0805d0fb61f7c00687710ede03cc078800501ae058c0b0825104a618327f1c00d0fb5344e6898e948e9b1d3406c4fdd9d6639d40f18e869fab361c1fe8e729f9b3e7c7574f99a01e3aba761ce9307fa362a760ceaf0b1e00fc41c8fa70de93afe2d7884c9d77017412785b103953abe2c785d89d4716bc335884d1d2f404c2234e89908241dc8814e778f5239463e48e1f86e20c6a634c41f049e024c2db8c689bd30ff47fd4d918e0a1c2c34885869a273a1c0fc8eb290d3319c2db824f10d131a606d9055039521a63f790a30395218e4318e8d03be39ea431c1e703f239ba42ec5c503a9216e743866b1d650ebe2e483ae90b316f41d748518b6a406a424c05d20ad124602484908da7018c369483580de3f32417c06701092096029912c858f015c163482380c2437a40fc70f21b9207603290c88fef0e0482f430986de0c223ecc19f1fc5059e0a8816682ff054c0bf47238e321c8a0d7c19f035d06d60cf81b48367067c0d9416982a205a20b5c15102d505960a88164871f0dfc1c7439186fe0e421cbc37f072d06060a9818082fb054c0be417b82a605ea0e7c1a1039d07260d081c8874b0e041d241cb8342072a1d0c38107411e563ec87948f131f643c447d1905e1fda3bec82f0ef91d4e3e887528ed31f443b44751904a1d423fac8490fe91f1642c87c48f9b218c3e6474990c61d2204ac86301291f3e43487ce900b2144402476d90ba1db2006c85b0019159e41a856689cf208c273481b903a139a40cc81f09cd1f3e40c84e68f9b206c27343338f9e0cca3a4c7cd066500363a4800c8ea31d4400647538ea60032633c5b700ca107c4264c658b8641325abc06921cd0ba61c382e89663069480c41b18b2a06c2420c065204920861c48fe88fcf14d47f947dd83e63fe23d0c0770f411eb62df8fe4841f069c10741d5834a07521f9c38907e505d60ab8174838b068c0e241c38346070a0dfc1a3037d07060d181c0875f0e1c1d7446d871611b20dec1a3037906260ac81888f4701c47ee47478a463e62238c05f00ca377a1d8c33b05fd02463a38eaf01220ec4238806900be37a486a80848e9b1dc43ed4747876242e41e88eba839b16c40d08fd50399092e1658340848b091419b824a88e30ec4238806b1d761d343a380908e9b0ec475d847100d639440318eaf0e8f17241e88fbc88e3394473b84711d751b3603680848c1b139c19990a7104111c61d8806108e118260368fbc8983024c06d449182da0474239c021018511c604883a387a20232130c06d025b170c7de409187463a5c048812d210209821c9c5fb0c7909860488eaf215a04b40489073025a39442398e1f02823a5c2388e8909221bac1bd8325054e0e4c1308de889231bac1bd832501220b4484242618762019c633834104c22cc21cad07f10990e4e6338e5108e6387c0a08e9708e23a2409686eb06f60c94153911d072a39dc0d08ea3007e419407780911d5e16bc1c083930fa21d4c3d69059220236421c9ceaf07021f941c988411d7d0e560968e5108e6387c0a0839488e339442398e1f20ca050474b812d012211c473b82f320e511ce75d812d223e0ec474b80450122421c04244719d5e02440f184c10fa21eb48494395872a3a5a1d1d11f02590e561798608825b024409683b10b960bb61ee808c825b0ec488790711d46430470f8eaf012204b4384870f1d861834760412d876201f40969071060e052c3bb886910321b34744837b2182387c7288ea3007e41940488eaf0b5e0e046338c6918ca0bd419282ed1d86447432c85d5107220dc42e885b0fba1f9c1ca8393074a0e8c239847107d6124427346cd876204b472890650e8e06840488eaf0b5e0e040f19041106e216c3d187e703960e94127848f0d9a37a2096d0c11c3e41c4832874701223abc2d78c6716ae03bc85d81e31d120dec19282a71d4600fc09685d50cb24472096c1a101223abc2d78381076220e441b885d10b61d343d187e7001a073c1d1824d1a26024475785af0762021400880431b2204b4868511d853a3e2414f50c1876201148608e51218f01a404250c1876241c48608e891d46431c0338de91d5e1d1c5ab9065034202442d78c6706f6433c1928d91007604b42ea865921af0a747c5829ea18f43ac1d8412d870220e441b885d10b61d343f39059025a0e92860d0650e8e024475781e32177410441b885b0f46424a838d071076642e604683b0a0e31d1c74b90711d5d1d1e0488eaf215a1d1a853c82f0f9d1d1e73b8747214d41f60d2901904d641f2853c3b11c3e21ae022885580d602123f6c2b102451d1e73b80911d5e16bc3a388550fda209441f8e77012241942ea81a5076202443348e8904ce))) (q (q (ReplayFast.packedGroup 6 0xd6c6f882d70e5e06240c98fd302e903661fe80d91ae11d3617a86f11be506861e88dea81b30fd41fd9045047637ba002c08d000a0f6c73c808d000a0f4c1ed80d10766024402e8eb11d4a107c63387e90fd61db43ba880501b2364c02190e7003242b463387eb083e2014420873f0889001606886eb011a0ecc0488005083e017c0d08c571cf616bc42687e90fd61db43ba88051cf239cc2c780d91b0e199c37e86f11c3639c474083f505de41122e6ce15088311bc01f86f48343017c048841f0dd602341d98c670fd21fac7d3876d0eea20140d08ec51d4e03646ca804321ce006400d90a91d9208ec82280c307ea05b4711803f072211bc26985430322110432c829e83430ecc0488c670fde428c3f48fa70b6e017c20f83990dd61d343b8837b064a3a240e785d10b9a093414a8e0f07ba0684021823b1af6386c3788d969c371fac40287e91f4e0e3c220846f0a86134a6cbc3f507f640b48808ece9af7317488086f11d5906861bd805f18ce1fbc85185b70dd6073c126829d064a1fac40287750fd21db420f81a105ae35ec06c86f71b3135ee37b8eaa8343319c3f588050eea1fa43b68fa70342017c20f8e1901b235ec01f86731ff60fec6cb4e199f4e017c1c08e1b1b1a03bc049912f0e9d383e1d98c3f1c9a317c8678e0f1cad1dc61d98c670fde428c3f48fa700be107c84d83951d26010c873858f00361dc47fd838f007e11bc8668e188ee30fd41fd90df20891d3663387ef21461fac40287750b6e068402f841f16ae3a240e785d103ce09341ca837b053a2d5c034908721ba11141fd86731b2d001600280d3a1aa39d2002c091011a034400280d31d660f4476240d39d420174375874d1ca60f446308e4f0dfa3a541bd80d31c3a433c6c78fe302561dc2069c5b106fe01740d080ef007e3f8c6c7912b1ff61f6c074800d01a6073a729d0d51d611d3675086eb0766394c1e88c611c9e1bf474a8ec71c3a433c3a68d8e9d8f16c402e80ef007e3f8c6c7912b1ff61f6c3ef80e9100a11fc2e884449ca7394c758806d21ce1d346c9400596ae001272bce5701db0fec7fd4005800a39d41e88e78800b3a841bf80690766068402e8ec707a23acc6c78ff9012600ec86e8fe3210a448c07681e7000a3a5402282f520f23ae43778eb69d8f41cc7584ea19d4a0f4475040d1811a03441ed8ec71bd52106420901308853b1e04680d107b639e404680d107b60ecc048805d204a107c63387e90fd63e9c3b68775100a448406c8d930086439c5ab80190036394c856901902da047c061846f04763b1c1c750199c42406401f867d200e3b1e2c98ec6a033388480c803f06f6401c14f8593214d449e33b8856a24302341ed8ea4a10f01a45ab90c71b1a004c04990870279442e38085f0a04b02340688ea987a6210e1ed8eb081a302341d9809121aa03446078ddf1bda37ac6f38ff908e237942c7910b1bd235c45ab90251bb220dc074900521361fdc6f18df306f61c24880832481a3435404683b301220f74421841f00be034475450a987f6164c1c7900708de00fc8668e229d5339ec73985af0b1e2134802883720490346421805f083e0ecc7fc8c670fd21fac3f7876d0eea201485180d11d4e03646ca81cf049a44c476483fb0cc2111206cc09300760ff406c80af088605dc32ec15f01bb150c0ca40d18766210c0688c67200a20dc3f790a30fd61dd43f48fa71ff2017c20f865d225a42a41bd9121224e0374126829d1d5219642c785d4a24f05dc89481931c9a395c0b68e0f807e383a890c3b318be44a406c80dd012609346cb8673053942a67498eb58b1e4092068cc67200a20dc3f790a30fd61dd43f48ff90342017c20f838100d22d5c89380d10cba036406e8093049a36346cb91210ce642a41ca4843876639d475985b11d42448474a837b0b1e01748998e4f22521dc46c790e7204a20e441b88431f4e03a40e7824d052a0a74108823b0cb23ad41fd861b1ff61c8401f8eb720f638723b8c0931bd200ec1fe87db0fbe1dc43b780d7016209341088294a25305dc0cd8543026244a23a6c05d0e9a04ac7f151339d420dfc73a805d03423acc2d8806916ae431c6c7802d008a024c86e912300093aa67549131847619cc14c4e579c9a395c7fd823b07ea4112068cfa700ba06840bb813d207203b40e780d10e9e44bc6c6803f1af544be6f480371c3544b602e909aa2570fd41fd904504763ad27f1c37f00ba06847f151299552133c552474d81261d346f451218b1e079c2ed9121106d449e03490e71b2a024c06c8177027a40e40768e23006e1d4a892c5190e49448e02e81a102ee035409e80ed0ea21eac0e7465d8b1619742ea512180ba03a484d511f90723e9c6f4911da1ce35c286ec37f012637a401d90dd0fb5442e7d388392049437e11d8e9ca1bb1dc400680d901da442a86ac06d20e521a602e8868a1a3145427e50c18b620ecc7438c67200a43047424f999d7619ac7cc50c982da002a860c8370cce3aba85cc517082142b61fa83fb018e429e11d8ec6a10b01747fc90a7210a3a82853c41f1d11421e0bb80d8a10b37a43ed908181d211fa839c5c31f693f8e049803b1fc541c62a183f5089141967578de4a033406474c416382c6036a1cace9b1b160e54749505f9d1a3a141ca8d889bd300ec6f450598fee37ca82bc5970de9) (ReplayFast.packedGroup 6 0xae6220806b21f2392443582b9056a3df4767804718bf169c0e1486b80d61d34791879d1ef607e404580471eb2317c767479d80d63ddc3a68f2319b20f6c6f785bf21f23b3c82d8e491eb207ac2cd80411efa0aec0d98e510f3911067bb886b08823dec1ed85bf20b511067ac82b100d61d3479181f90882317e2c7806b1be6317c707486b860e37c443582e49c1f3eec7b34df380820edc0d98fcb2081317e7bb83b307a23d9c7ac90410082317c41c4df180d6106a6f7c04700d636326f5c5a10381379e20f8ea29bcb1f943aa81b29bb3163c7ac47bb80ba093c2d887ba847b08f40de4dd5808620ba6cbc047010d36362df85a103aa070c7c581c094ef29dc09889f08e9b1d346318ef69b0b0f5c0464d7b9dee217603590e68e9b1d347bb44eb80da13aa3a6d10f10ba38343a68e49011a0f441eb83db1eb23d9c7b78f7b007e319c3f48fa71f8e3fec6f483f51ba6411410882331d9e07743ec4d71808e06f2689cf6700da3f0a3a6c74d1ece01b47bb83d121f11d3602288551dee02347bb8f5907b63dec1eb8f6f10ba383402f85af0766107c42687e91f4e37a46e987ef21460114875909b1e7e41ec7be874d03ba3b3c11982d303791d3602f86f70e99317e7e381b290bb019c04280670022200a42dc38f0fb5210e7be84850245210637e85da907b0084091480384d20392400c3950fdb0ff4506455fa1ce374a276c0410dea06cc23787ec890716c47cc44419d9e106e0238084882b16c40f481ca872b1054276841a871f16dc032831b81d242640e541638b1e3af46f4412784de2172078cfcd1bd1036e241911681a311bc02dc2b10015001634f85868007000c6f58091011a001400184411bce016c6ec806300d60ecc1ed8ded1bca03446f182f31be612546c2911c81a3000c0468de507b637b404880050882379c1d985af00d6439c6b88c631bd237847d3866b03f220e4832405b800611046f38005011a02446f582fb1be616cc03590e71ae20ecc1ed8ded1bca37a47d3883918c63784178866b01e2378a001c005000601ac87385bf03aa093404683db0766024402d841f00be3a946c9809307fa00ec0b1405b80063aa40464003800a0244068841f06360bcc0018ecd05e2395424a8a9080070244068841f00be02341d985af109a401441b87eb100a1dd43f48fa70636001403590e707320bc41ca8c5f071e111c2a181270baa1bac269846f1662093402d80db00061bd2093c06b21ce157c2c6858f1d56317470c907d008a1214093438f80d6439c429838e872b0e641ee438f8cd636245988093049a036a18dc091063602341d9800500d603441c78ea700be107c1ca877121ce36523b8c03b07fa0586222880310023e9c8028160872b024418d808d0766001403580d1071e19b4746438f80be107c2d7884d0fd640144028837071e0e543b8883d088a07e48738ec2907b3abc37e8e92872b19ac3b8438f8b5e21348028837071e19ac2ea85dd0b1e07e4749438fa1ce417a18dc0d100be024420f800500d602341d990eb21ce0e545078315061e298c528837903430a9c16f40d1800a01ac04683b3012221041e88ea101a2163c0d082f321ce3ae46c785ad1bd23e9c41c8c6310b61bc42ea41a1811a21040688ea107a200141d980911b1a318c743885b1a2606842ee88391f4e37a46c780430766177441c8fa71d2a163c1c783b30bba20e47d38de91b1e20f43e4883b100a35ec70e816d0016047c15880210636436c1b78842871f0ecc23784c9099a0e3c21b8aae9af70ecc2ee883d0f9220e47d3858f007e35ec37a4d8d811a21041e88e9501a23a8400283b30122318c743885b1a2606842ee883910763e9c4028de9088a111c6c783f50a86010c6c68e1d02da436c0108a97099a047a6c6c5dd10723e9c2c7803f1b1a1bd42d6846f08ea3ae426987031d6d36362ee883d0f923b046bdc371021a0c6a421d07103391306157846480b739346c6805b09812106046844107b91dc674686fd1d051d362d7858f20dd17362b9863c888300140358fb283431bf474a40d3868202663018099041d034606888431d6503461e883d31d8900160688ddf0122023400280d31bce16dc2388de1076637ac1ed8ded1bca078c3358eaf210220da069cde107660f4c0368ded1bca16c40f1866b223e3aba068c005011a0ecc04880d1083e017c0698e6f1cf20f6c73d8e730b5e19ac2c7884d0fd21fac8028fa70eda1dd440288370342111c22285d50086439c2a183f50dd6006426990db0b9906867398d871faa024c01d8445016209e406d40d381a2017c048808d076616dc63387ef21460684002808d01a60f6c74540d3811a0ecc068809118ce1fbc85185b700be034c0d0c24f039d034e002808d076603440488c671d1a017c1cc9005106e1fac40287e91f4e16dc20f8e8b21823a1482f858f0086439c00c8eb50dd6174470d844707ea150c86d84d30882385a068c0d101a503662c980930076085c0588faf200d0346048808d000a43544218e8707663acc7ee885b1ff23aec07488371d5e3a82002c08d0766024406886eb000a303c6ef81a11bce11c42db8deb07b637b46f286fd1bc60dec192874d1bb203643b890cf1baa00fc7fd87db01d2401488090588ee33764375837b064a16dc6b88de91b0a1f6c24a80e91be6073c12682950dee)) (q (ReplayFast.packedGroup 6 0x2c7c7b38fbd0766020c3b1876520ba3f1c3df883f03660a2c18685dc82df058c6b7816f059b013470c416f8b8a075418381631ade0b3419a8301028a39240b782d90c8d21760b18d6f0ac701d472a42cd82c635bc66c826b0682050c17b8e6c847b3cfc0b18d6f03f619642e2805319b20bc41758e6d047a093413581d106820b34016885d1d9e012c0268dd31eb23924049837f078a163c07780830ec641743a7883f0ac6176242ec02d02c635bc0fd8591163e3d9c7de83b31d410b3679f81631ade07ec029885d1ece3ef41d982cd1d9e00cc2c88ea181061d8c3b2905d1f8e1efc41f81b305161774158836f0dd60c92166c1631ade07341668dd3037a3aac108911a90bb058c6b78053163e3b3c0e6885d1ba52c7e2d783bf163d08f617585c502c635bc02981d50032003c03c8f67077e16bc11e8ecf163f00cc2c884a4847b336411e885d1ba60734750485d8b5e058c6b783bf1d463aaa11ec1bd03820b342b5823c86eb17140b18d6f19b2099c1ba81d50032003c42e86771ef607f40fa8f3f1d9e0bac58f8341044e3ac6301820e90bb099c2e290ef04ce17140ea800f02c635bc66c8eb11ef607f40fa8f3f1d9e0bac42e4eb182c635bc66c88571d623cfc0f88ecf0382070c118822720453ac6190829c86eb099c2e283751ef6422433b80750ab6215c3ee8f3f10671c447bb47dd9cda058c0a18d6e8ab719dc87743758b8a38340b18d6f06ea156c1d983bf10663d9a2adc1631ade014c7558dd30ab63b3c01980828ab7099c2e281631ade336402581d50ab601d472a8f3e86eb099c2e281631ade38340298cd90ec240141ba8ecf03aa003c03c8f67077e16bc426841f1ede19e432b856b0c0607040e1823120450dd613381631ade17142c880330ec63f1c0d982b106ea3cfc15b8f7d0fba39247588f6700f23fd47da4eb1a0ba20fc0b18d6f077e16bc82085d90dd619647bb8657090a3ab62bd856b0d890dd63b18fc702c635bc01987d90422164482e883f04ce171466c81d500f20bac7b383bf0b5e176432c8657052e180c1ba83409d5700bc02980829d53013416e8c5e894b0eb404144a3894a128c27e4ea587ea401a751d05d107e3abc7ac4ea184560d0274ac2d302393a262c78e818dea401c73bc50908be10243fa88189b1b363476744919cea210c7b38def1c9201247398ecf1eb2210c7b38def1c92166c0d99001056208442484e7582c635bc016803300623b3c7248e738b42393616981c2856f0adc7264e5782c635bc04181431eee39b482987c91ecd39560a18e6c9ca701dc7e14e518b36401a6f9c5bd1be5393e0a28f3e9c9b16640d94e239eb2387e2cd82509c3b0a9c180480190023dba70dc55308b538660a28e489c2b020c80e81ca9c1f1c441ea85f69be70f2c1744df18b7a1c441e785f49bdf058c6b7813f1cda414c7bb4dd98e2217c26bdc13f1cd90b160b18d6f19b216840e181c106b631a47368d131dee07940f08f3f1e46089c1624d1380ea3632162ccd9058a0d02634c1631ade050c09f8f3f05a6392258fc231059a06f2435c5c903a921760e181c1059a089c1a0484382c635bc3e4c3b91eb11d362a1819c8abf04fc724455b839a08cc0e086c70ad215ac1628b1f1f82006411ec20f06810736166823c82c73ddc0468163039a1d3479183db1ef6078c6bd41cd9eee058c0e68f6700da0f4487041cd82c6010c7bb81cd0b5e16dc7bd8ef707b63fa20e6cf77039a412c7bd41cd9eee1d347918dd9039a01ac0338ef71c1a3aec07488370f4a157a0e6c1630086021c6ec81631eee1d3479183b307ae3dbc7ac87a5039a20dc77b80e900ca21a40e5855b1c191ea67ec80868f4b19ac1dd85d882c73ddc0b1855f9b0a3dba0b1cdd31eee1d3479181630f4a157c04583b307a20f6c7b38f591ef619ac2d780f08abf058c6e9874d1e46011c7ac8ecf048a084c2af47a58e9a3c8c028806d00d6019c7b38ef718d238323cec5b90be9058e6e981631cda3d6401d83fd011a3ddc3a68f2307660f441ed8f671ef6018c33581e302c221ac77b41639ba6058c79f8f770e9a3c8c7ac808d07660f441eb83db1ece3dbc7bd85af0cd603c40f182f11ded157e21983fd072a2bea1d1c3fd1635058e7bb904b02c50c6e02381c08573401c7cf85d882c7058c37e8f7a839b0f043a68f230cd603c442e8dd282c73ddc0b18ef7039a3dec1ed82b90b6e344a15cc2b9063500e601c821320010ae62c482b91d9e166c7ac42b9839a3dec3a68f2302c63bdc0ef8f77008e0e8c0e18e6d056239dc15c431b839a3dec3a68f2302c63bdc0ef831b1cda0ae43d287a91f8e1f242af8ecf008e16840e182b11c3d157e7ac81631dee1d3479181df1eee01042af81b32002392415882b704263df46e9848521910c6e0e68f7b0e9a3c8c0b18ef703be3ddc8298f6700ca0c6c706901b0f4a3f1c7ac83a31d9e157c0208e490366011407a82b1056e210a2afc03f056a06ca1d1c3db008e3ffa18dc1cd1ef63ddc8298f6707b61d3479181631dee077c03280690e9a3c8c0438011005a011c0218ecf1ba6084c800831b0f2d0ae6030847e839b3ddc0e683a31ecd07367ac81631dee01943a68f2303be163c1db81cc82c73ddc3a68f2300d61e747bd81f905720ecc1e883d71ece3dbc7ac81630abd21ae035841f024e3832220c80b1035) (ReplayFast.packedGroup 6 0x1f767df81808f931fd43c246098b8e18223b9c5a7037d1dae1f984fc8df70c842fb46cb8b4206fa323cb2701aa2c1a2adc077075505ce2cd8038824b0124092815702e613f224dc5b703950dd63cc803882c73ac41a040d18ec203a406840f580661e6416c40d18b62015c23f40cd81a203340b18d6f024e3bdc02b80f51d9e00cc42e80830ec203a41ba86cb1ef50dd6066849b06ea01cc8698dd310ba058c6b781271dee015c06880f51d9e00cc04187631f4e0a5c1e58e231edd13b62d885910cd617621bac85d02c635bc06681271dee015c06880f51d9e00cc041876101d2126c14b824d082a0dd47bd449b9ece03340938ef710ba058c6b780f51d9e00cc02b80d121410c8e29c8730852f01cc09640f582c635bc14b80f5076604b47b383bf077a3dec7b785b90b421f2207ac297019a049c77b80d101ea3d9c2e1812d1f6a0c8c7248ea91efa0dd47bd858d1eee0f2425484bf1eb23dbc736876b02c635bc01a84a91cda33646f490071ba60fd411e814309463cfc0b982d300150dd61e78f7686470a5c07a8f670b863ed40b18d6f1eee12a46bd40f5819a049c77b81631ade03d4724803106ea0c8c16a8f7d09360b747ac449b81a241a43ed432386ea058c6b780f51c9200c41918f7b0b420a5c06681271dee03440e1801100963d6424d8f7d10b60b7224dcdd31eb216e4068870d0be219d4400437582c635bc07a8e4f1c910b7623a905681eb0c8c7bd8297019a049c77b804d1ce60b7407a85b702c635bc02b80d1019a441424790548647058c6b780cd024e3bdc02b80d106463cfc0a28e491d523df437d8772864703340938ef702c635bc02b80d1064631a416982d51c923df42c6909302c635bc06681271dee16dc02b8cd719b6126c7ac4323819a049c77b85b702c635bc02b80d119ae336c1ba83231c923d6423f858f09350c8e0b18d6f019a049c77b805701a20c8a1bac1631ade03340938ef700ae034409f8e4906470134191429782c635bc06681271dee015c068800f00e601bc7b38e6d052e3dec1df813f18d23924191c1c31d5216247be86f721750b363ac8818852f03340378e6d001e168463481c281a303340b18d6f024e3bdc0ed80d11d9d049e038812681a303340b18d6f03ca07a40f08f3f1ef63c8c2d082690cee215c06881c306460a72068c0cd0022003c40140cd82c635bc0b78ef7059a03340ed8843009a3b3a066c85d02c635bc70680531eb200d4041876101d205bc77b847f0aae058c6b78f59006a2174706805301061d8c7e380cd059a05bc77b85b11ef612447679001042216ac3b080e9039209341278f230cee0a5c2ad83210be1033642e81631ade38340298f59006a020c3b080e902de3bdc066847f039216c4126824f01a10b763ee8f3e81a33c8c87f8f7a819b3cfc066885d02c635bc70680531eb200d404187650f7e1d8c3b682cd02be05b40c88dd3012602bc1fa83fd1ede116433c83751e45033642e81631ade38340298f59006a020c3b18fc71f4e0b34066804d1d9e166c37a80d10365033642e81631ade38340298f59006a020c3b18fc71f4e0b3432381431cda03d406684ed08de3b3c37a82dd0b2e3df2323c85d02c635bc70680531eb200d4041876101d21d8c7d382cd02de3bdc005864708de39b441186f490bb058c6b78f59078a3dec7bb83c31ede19d41d98e1a90870b340b78ef702c635bc0ed81e503d23b3c79f8e731ef520ce2ba908c8f9319d42f9459980960702166ce4902c635bc1668e4e8abf168442b43758cb205bc77b81631ade0794706824f21490b367248f77059a3dec0b78ef70b62058c6b781e900623834029900902c635bc1e383bf1ede3d9c2e187a11af50b360b18d6f006205bc77b8e0d00a60b3476781db1bde3d9c2db83751e46406c3d5905d0f92020a1bac1631ade37bc7b3816f1dee0b3476781db006238340298843010619dc0b78ef702c635bc1668ecf03b638340298375213e3d9a1bacf770e220f3c2fb42cd8b420b3479186771066215a166c5a10b72058c6b7803102de3bdc706805303c237bc7b38f770b6e1c4416385f50f560ecc889416f82c635bc1668f3f05e239b42af885d1ef60b3479f83751e46058c6b784911d9e07b40b78f5889230134739416f90ba3dec1668f3f1cea05bc0b18d6f1c1a014c248879f20ba020c1d988330bed12460b7885d1ef60b3479f8d8d1efa166473a81631ade38341ba8f2300a600e40d98dd305621244041816d0ec6002c7d3846f0de90b360b18d6f1caa058c6b783751e4607dc1668ecf006621747bd8e0d00a6395c3b18fc7056e3df40a28f771c9212147ac908b0b3600e46e944ed8b3613b2166c1631ade21747bd8cd90fba0b346894d8d8b3e1c3442b485d82de0dd40b18d6f1e46158e0fd8669142d12ce4088496888f19a475743a189663ed216cc591007108f604d882082df196470683751e4617140b78f7b0cea3dbc11e865103a90b161098a02847b08f479f81631ade014c00780791ece107c16c81ed058a3b3a16cc1631ade0ef473a808320221d8c3b087650aae3e9c80288050742111c24785431eee1c44269846f0dea3d6211ec1631ade014c1b8856302c635bc0fb85c519b20754126828b0f82417472b802d006636320b7c65902c635bc2e2805303f608f442e81d5049a05bc76780330b22)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2441c80ed17f62ff41eb812d17f20edc2d785d8800f236c00383ad17f2129460081fb0cbe170c01685950b863ef41e48bfc8b2b2fdc1e2858b17f603b47d388390bb216b47da8bfd094e3022252c007075a2fe42e18fbd079e2ff21d6c00711b600b42528c010b722d641d683b917ed0eb601684a51802016404187631f4e3f1c6508bef0b2a0eb2650c02d009a2fdc5f48593200e0b7446e8bfd1eba301a5accc0111b6005400b8339067e091c0f081ed03ee2fc45f78f9f17ea07542d081bf0af61f0618f90e8875b247c8008bee800f236c0168339067e091c00387c1075a12945a8c865183d129602c865f0b1607ec1df85af09490eb61d68cad077203621d6c65f0b1607ec1df85af075a3aaa3e0c7c1042e13ec27784191ece329a3e0c4fb09de170c7de83b308321f044328b588f83085c06c8b51195a093432f81fb050e3aac82e87c096b3085c7b38c1696a3014c06c8cad16a207ec1278415203a3aaa5a8c1d518f12c0e1d983c7052e32ea003c00716052d3e080800c960713ec2778417042e0ce419f8247007323745124007960607b42ca80390f3e417446d802d02ba05647e2800706ea3aac02c8057168730647d98c7a800f19d419c8007042e0cfc1238b43077232c433a84ef06721cb4331872116b12d0e27783390e5a07b42ca80390f3e3f2410b802d067e091c65f8cb7169e1c441be8b4319392d3e27d84ef0832329c2008397169e1a545a8400783da165401c879b0ede16e410b802d06720cfc123859f1f5e02c4003837507663f2c33a85ef0e1a1c2c1be8b4319413f2e10b8339067e091c27d84ef082e28927d7c02d06720cfc12384010b3e16542dc82170672237433a8faf0bde1c341be8c9b1687198c1b88b429f5f07b41d983cb06ea01646534f5982ae041c5604b039f5e085c03e8339067e091c27d84ef16063dec3318b010cea105c04883ff15f52c0e10b88db06720cfc12384fb09de13e402685a108323f2c7ac8f4d0e5a122c58181e118f230a464284011f9b11d45a54b0395f62c0c46e860f0cea2c027acc21718ee326c0f08f589f97085c19c830703ee0df41b88af69f5f085c19c833f048e3ebc0fb8a029f8305740ac8fb384de03aa7d7c5b9042e236c00a801706720cfc123812703aa3ecc2d086cb1f5e15ec32590e90f5a0c7c1d98c151936036620080d89f67316c7d986751c1e31aa7d9c339067e091c27d84ef082e02441ff8a249f5f049c2dc801706720cf402685a10d96407c7cc8c1519360b8c20086a321ea03627ccc33d09f20bcc7cc4f9f867a13e45f78c0117ea16842df82f30b0e3e667a686909efb11d415d8b3e9ecf10045124f5d87aa416a61fc145027e316c1788c3e9eb3100457d491f923e3d74602491f8426085c637490d82ba056407548db86720cfc12384fb09de236c64a8bf3123e106462c8219121a1004645491f97e6325427d815b09de05740d1802b0832322c2008898922f31e41278c16921f056c0ae891691b73d9c19c833f048e243c0ad815d11b6085410b8bef0346247c0154941883e3d6248fc21709de13ec20c8bf1067e21941388be7123e093c30b8932923f2fc419f833909de09c45f3824f0e56250248dd01d0105245e0e081a30ade00aa46dc339067e091c4878f6709de13ec20c886511b524360ad815d122e246401548dd91ba0ffc1fd8bf691bb2fec2008ca891b70cfc0ad815d02b209c448688dd0056246c46d8f7d122d23760ac891f123223747bec0d5182e10045f34f7b9ef6075c0f68bd09ef7315c0f08bce9eef3ddc0f781e318ad3dde63681d719013dbe43282709ecf0ce419f8247121e056c0ae8c0519063d9c01581a318de084c0eb88fa9ecf0ce419f8247121e320c602815d02b20e1c6578cbd007616dc0328f6f18de084c2cd81d720023d9c3cb4f6f8ade07027b3c0e92036072c8488c20921f056c0ae81a5005615bc4878c051ece07046374f67842621fa487c90f042a21fa487c56f121e085c43f490f83822fba486c15b02ba243c486802a9ebb08545f74f5990ca2f9a0bdc13102f51aee28f835f0d753d3616a81be9e7f02ac0b44f238c9e3ef277bc61f0c56161a764c4370a0602ac0b487c91d913b3e28388229d9b0e242084ec98a063832763c6290c3a161a762c6a70d72161a761c5750ad21b1275ec3e707be16f47da48158eb22052112c0bd02e9087e1128327043d3ae67a68d6107723d7275bc67121853ad61da83c31a793ace1b287289d53117c23d423d847a13f270cc5271c313a861a182771d410b0619882c09d4713941fb84788db71b6c29e87309d4308041104e7588be1f3a739c5190e5539b61ac872a9caf02ac1104311868e06b418882c29cab16940e047dd86da14d41f580d50fb9393e346846c9c931d6c12d4e1b8b4a06fa3dcc6dd0e611d6e3c987b882d7386c3ad816a9c47169c2d2872c9c37185c28787229c330d943954e0d87d610226f7c6af0e51374e2d190c29b1b074417e4cdb8a320d8c29c872b0e62189466d4d1386c6344a6bdc2a705c535be27984169a27146442e4cdb8b82048266bc1db1db531a63c4880c830314d406a8180964f09042d281c2960f0fac216485d8c621caa42dcfbf0859210e2e3904c8fbb1f742164823820e059a23ec80b08ed0ace23e84fc84470acc11148038f9205aa400c5b90be5) (ReplayFast.packedGroup 6 0x482562c4f50e61212e27a81e303f22f445ea82f30e612106334858f1bd23e9c41c88411d5e17540f181f90de22f445ea82f317c921062d585ad0b5e2f945ec84a71f691c260f782d88d0b07ec6048c7301ea015c0298c871f8230922edc5c50b82321a1d6c059074906d60ad8157009a047a097c5fb203d03be19c815702b20df40c9407f83ba3162027c38707c500061d68c9317e63244565800100fe32342d7804f17a6011c6458c59076e07cc0ee8595191231d464782f31bd20bc464c87db188640140318495074901fe0008acb075a324c03f8bd3009f07d40278c59009a30aa03fc001159632441d68c93008e0f4462c81dd1f7631d2027c1fd03d2322463a82f100fd00061d68c931922000464583c10b2a323a006c15b02b212a409e4001875a324c565805b005a32445f984fb02ae13bc0008047008a16546458c591856323c2098de907fa1f943aa81b3020e2af2000c3ad19262b2c02d800d005a32445f98bd30002020c077804f1911016e2c78c8a809f1d8c7e38fa7005a04bc64c8709036a322c027804d18560b7464b868705aa1b12027c02d02ae316402d804e836b3e9c016846f0dea322a097d05d107e16b437885da81df417441f87631f4e322c2c78de9191e21042d78b4b1919000602c805700aa323463a8c430b921e8417d8c8b191e0bc464c83fd191216b4000400d959600b464883ad19262fcc003833f067216242b485a50b46322c1208c59192e00340778bd3009e0f14097846f0dea1f943b48755056e3224041805700aa06d2097cc9317a60f1462c8157025e1e7c02dc05b036504be82e8fc91c3e323c041805900aa32343d08c4281df325c62c8c8b067213bc19e84f9008a30ac24582e708ea0aec529400d98b2067c645837f192e00b419c815709de0cf427c815903e607d40ee8c8917a631d402282f305e230ac24582e71932310c23a82bb0d0a1bbc0778ac5167e2b8c88680a7025e00344254b4d83fa07d46448e4d18b12b2e565859519212cf60ad8157023d2b2e1d68c93000e0cfc0ad833902ba2b2c01581a3034a15c42bf824118b231d42d881dd191e2fcc27d84ef1916104c1e080f10cb21902565cc8f075a324c5f984fb09de0e1c645841307820ff44ba87c1810a0f821d6c00709f6056c277815d0f82236c1d6802b1596104c3378c910afa167419c84ef0c7a1ca456fc70b0be12b2e3e088db000e324433d859d15830f542f943ad8f82236c003859d067e0ce427781a30afe09046488ac10cf60f5431f83ad0e512b0619c833f034609042bf80070b3a13ec277841321f5247e356872891b7056c0ae90ca8f83324400a8017000e16e42ce833d09f217ec6c890b6897f15cc32241b598860bc463a403982b6056409e4007800e00e4645407f827e310a01cc00717e6325446d8339067e091c27d84ef0b26100420c803904323164648804d1856055c27784f900fe06fc2d38c97091611d45bb8107159501fe0238bd3009a0ce419e81bb00fe0f141dc8c93191a16f46f884bf05c501fe0268c2b008e2f4c1bf802d02ae401c3ed81b512e62c6c564807f014e2d3a0dac04d1856011c5e9815b02ae056409f81451886322409e831d0986065a01cc4ef09f610640038bf3192a100446d8339067e091c01c8047009a2f4c61581b5028a322225fc3b320b632420dac1b518560b547ac8b3c836b30ac27784f9192e122c7e6403989de13ec20c800717e63254200859311b600b419c833f048e316401c8bd3009e12fc0da82d70e5a425c64b44bf97a631642008c8903e22bea0dac40102b22b7c2c98157001611bc1cb87e50eaa06c404081db168a31d41788c4302622d3425f8c90807331640ab8ac1005a0114615810702ae06d43cf8fc91eba0e5a003c8db06720cfc12384fb09de001c6028419195e00e45f08047123e1f046508cd9198a0f5c6664cd987fa2892650c0ed194233562ca8ccc994332f466283b5083e2d1a3e0c00706720cfc12388db195e00e45f08047123e13bc27d8419180a04b41e68a2507fa3312076c865184100e6432800706720cfc12388db195e005c00a802d180a00e4637804d01da333c1e281fb0b1e308475587630ec241746668fa701d220fc6f48ebb198a320c3e0903696970f2409647c18b5a16bc66c8cbd094e0f241d740ed995e00e463787c101da0ecc1dc8fc319791f062d081e103ee06fc6418ca50b7e07547cc87c081db32bc01c8c6f0b4230e407687631f4e0b7466a8f4d028a3292076c13f01063334628805920a632f201cc1ed02e61e7c82e80ed199e00e465e80590772020a076c1ed02e61e7c82e83c51d56020c6108057121a09bc641403983da05cc3cf8fc920ba44547558e1f184237cc662400791b60ce419f8247000e00e465084f909de011424384fb083203b410b8cab08022d2c61a81571ebb04245604e0f8cea115a65fc0930161328646d800706720cfc12380ed09f613bc5eb84010832236c0038339067e091c0768217144900e619c833f048e236c003803896b307ac0f78bd517be19d4707403981da13ec2778419007216560ab8159094900e610b8038894b154c0ca40ed805a2f1c023804517ee247c5f780ed180216e42528bfd07b6416a252cbe917de2fdc19c84ef067a13e460382e709163df21d6c59f0e1617ba076c5930cbe07bc3ec879f1f8e)) (q (ReplayFast.packedGroup 6 0x155c4a090108167000401c80f50d0a0414003833f067202cc120885881672b24000803901ea1a1408284fb09de104c059815d02b6068c0ab81b515f62af447f802b009a06dc6188107161506d60f081f716ea31ea059cac9005e000402c83ad0fd21fbc7d3876d0ed232fc059808303c2326c1c8846f021206d464e4c9b9936305a64ecc29024e302a1d6c4fb007213bc2098ac9000203d43428105000e0eb40fb84fb007213bc2098a0c9937049c63c43ad875a13d485b8c458e0e1cc2616c7f71965305633787ad8b7e1eb42f8871107bd0eb602c802f193a078463b83ad0fbe1dbc60a43ad82b6326c0ac90070722155c23783ad036a123c616813d027e311260accbf024e305264ec15d02b6326c0d1815701062bec55e88ff0ec600ac7d3804d036e0e44616810f16152dd664e82f10922312409f8c3095930004108897381ea00e43428105000e216627d84ef082643f2082c4fb02b6055c277815d18022f7c6618cbb005e0ef41c0805910b22dd41098c6d0346104c1f08cad159225cc4ba80a70056013461b81050ec6020c0f081f7027e32043f58ca2820b3e9c3a7810507212dd66008bdf198632ec42c83bd09f6056c0ab84ef02ba330463681a308260f845648b4512ea00ac02681b7186e041c5ba4cc190b201641de802f03da020c3b1876d197e2d4242cc3fd19591a1600080f5007221646618bdf180205740ad83870d0a0694015802d195a035c636804d186e2b040ae815b070e0694015802d1802330c06b8c6d009a30dc178814519452b0609f8c4e81af0f0c56080d699431a7c3484c97834a30d242cc0070b3a1a1401c84f509f2325c1788df105e612e475e8858992f00e47e183cf06720df427784f50aaa311e0ab8159032d30d62ce833d09f217ec85b85870e1a1c1c3484b999866051464f468580721a142de80070b3a0e1c27d833f067213bc20985fb0cde190431e82410346161c85b8b4b8d3e1ca2560cfa11c3d243e63e8c7918ae0ff41098b448d0b00e407a800118022f7c6618c81195a015c0f0802f07fa0f0c04187630ec23e9c07490070aae0b1c0e58685183d212e0fb8ca28fd70bc46274775877232b22d9c02f006a2fda13ec5b304fa288413c8a6a84fb09dc13e8a2e8b6728745228283146d05ce0f681f718b500e60038671007216740b94375996e0ee46554285806600bc5f741738b7213d43dc85f081af07b40b94039800e00e407a800118022f7c656802f01ae0a1463681730b361e7c82e85b306ea3aac02b8c1f1f8232022d9c3b3077204b465d428597be035c33885a517320a142d585c30b8a3bb464080830ec221942b242858bf619c42d282850c7d159607482c7183d0a160d1833909de243c0df80171d8a1ca206bc5fb03c207b40fb8c8118da328c0d285c50b4a243c7cc80170b0d00e6003867101ea000419f8339042209042d28b99158230d46008ccb005e32b45a58cbb00b2035c2d588db0b8a01346408c3703c204fc0418c4f0ec200e4802848f0759035e5a58cbb00b20dfc017828519a616cc0f081f71902328c09381d505e2307c1268c4f01261fdc3f487eb0eea035c09586d30aca1d3a2d9c5b300b2056c0ac80830ec240143fb83ad1096313a142cb4b1976311c64b8284988f07840fb8c8105e6328a142c059005e020c6238765049a1efc1424c9782ae05641b78553032d311e33890be986b2b142dc80070ce20ce419f82410b4a17c42dc80070bf619c419c833f0482169427d815709de0564383870106fa1ca431e85f31f620662560c0f5000e0ce419f824117be2f742dc85a50ce22b025ccc3b3025a2e644008bde97330ecc5cc83b9100232ea5ccc3b3100232b207ac0f517320ecc0968b1f078a0efc2b14b9981ea2d3e5a78bdb07822f5a5a7c3c5078e32a258fcbd9076e2f5a420c0ab14391e860298055183a1e84606456399562d2c65340f59082000407a85628d0b093448642d9985e04fc0068c4681eb000442080070cb22c7c34280f505b11e6e6538acb18b90b6601781fb0b9613ec277841307c20b646538ca90b5e40441d1c41f10ca305a16cc02f074632d42d78059169d03d6420800700022c7c34285cb09f6056c0ab84ef09f205741c382d9198203d463581a3005632ac20983e7009a0ff42438c35159204245cc40f583f603d402b805318fe3f0460e42d9800e00044208b1f0d0a196416c8387005e07ec2fd85c30f361d8c82e8fa7107e177465081a30b4a325c2c38d911bd23abc16e85ad198e1a1c6644d918de21bdc6598687196132860488de918b9325e0ad815d034600ac0268c331bd230ba3cdc02f1d56020c02b8055001a31047e08c0c85b307ec10982d901ea1e6c02980550f7e0a1c126800d121a3032342c65903f62ff45fd8c97070e36445f78591006632843b1905d1f4e3f1c41f81b309da2fc40d28bf70cb207ec2ee86eb05622fbc0198591067213bc37a8eaf08de1a642d585ad180e17ec34281210ad932860418055194136460fd8c97070e056c0ae81a3005601345f4813f194300345f64c9797f216bc02c8bf7006a2d3e88c8eae963f19c40034ae397de2fe4565c059163d212e247813c9083001c2fd8bc717ae00ec2c78bdd00020ce4277866910822f6c5a5867117b216bc4258eaf10723e9c7e390070e120fd45e781a30b4a18f456285c1120a) (ReplayFast.packedGroup 6 0x9c4127819717be078c75d87a70f7e02b45f080af01b20a1a0cbc001006e2f6403c8077056a065c2ce8288856b0cf417e42899be22f720cbcbd3000200dc5ec807917a2093c067833f04e22f1c0078339048e2f846f582171ef62bd206cc6590b8642fa056c2170cbe0a1a01bcbd3006e2f745e3833f067205640568241179e084c06c8b5915aa035457e410187f21f3a06ccbc717a62f3c1098339067e09045ed841f144d02b60568bd302022f7c0008075179a0e645e3801f17ae2c7c06c8be10bf6169480f86830dc61b4c5f24101800201d4007801f067e0ce46f582c5048d02be10882b4806f000405681d1094a2f742a9815902ae065c1b78001015a01d45e6839907022f1c0498bd300a20cfc19c85c5015e2f2c14486710202091c5f087bd042e242c01b4289978e2f4c19f8339217e091c5f082171676197c0a08bdf17aa0f5437d40af8aa6003c59e848508de2f5c5f1803b0b2e02bc3ef876f0f7e040485f8be1042e100465f41018cb219c4144821717c102be5eb86f5072e0ecc58f83f517be19d422940ad97ba033c5e9833f17a209c41278684806f1db401b874f020202b40578211042e084c1fa8be1179e169475b468582ae05640ca8553094b2f6c222c41f14790b162fd85c5067a167464b90b7203e1b5c18042b5842639545e7410582ae05642528bfc8063056c0ab8031050a3a545f440f58cea2002059c831147100e66558ccb076e32da000c0f506720cfc01c8105008e09040598001056a01142ca8445058a2fa2222c4f909de0114243844504262ff2222c15715fe042455c42b5808e0ad207ac039020a011c07a80b3000207bc15ac59518d50416042803881eb03d40598595199503d60598039000e167433d83d9100102ce00380f501661a1466140b3807202cc0d280f519520004003815b09ea13bc27c815d020a169402381c300560e1c65a887903f2327c17982f1011e0b4c18f8cc9189612ec6638c330916125437784751769041607a8bfb000213ec2778413067e0ce40ab8241012207bc1c840f59076041407a81b587760f0465340f5820a20ec05985c503aa093415a81c701ea329c64d85af00be024c20f90f081eb05740ad80b3034a06d401582b509f613bc20980f4836b0414000883b0cd6001c05984fb09de00e42098685024e0ad419f8339008e09040da83fd1bd21f7c3f288050eaa11143848c0f083e3182082c001107619ac00380b309f613bc01c81a50826171434281d5056a0cfc0ad833902ae05740ac83870056011c1208105036a0ff46f487df100a037422441b5808e055c0da8390820b19ac1d983c11e4604140da8b009077001c05984fb09de00e40d284130d0a049c00082b5067e056c19c815d195a0ff441d83870056011c1208c6d0426289241dcc1f1976107c540468589ea1a1215ac00709ea0ad460086858f7242da15ac0010166049c5f385c503aa093401c81a502b6057415a804700560e1c5fc8471883e227a15ac1a517ee0f043358be702b605745f781ef056a00ac1c38bf9083e240215acbef03de2fdc020858f008a2fa415a82f3181216b47578ec1107220ec23a8fc70f7e301c5fe81b305161c3c158836f06490ad60228be917de0ce419e8bf505be0ad450341b5995a07bc62e4105836a2fda059c865067e04140598001000e09c434284710f5a1fa442c87090f3e3f246f4891690b3307c1278c808fd3315c1278c0e8f5b17ec85e447181660004342833f04e211c419c810504821fa41d987ad143a084c62e83c118d91eb627d84f509de13e45028fc30f591fa60008685067e11c419c8105048200e427d815709ea13bc27c841307223ddc3f483d30f5b1eb463d47e99eee13ec27a84ef09f23f0c48787ad83ae094a342c33f04e204140008bf117ce2fbc0eb824f140911c60598001067e2194138847117e22f9c20f901688e30cfc432827109f60ce408282410166000427787ad08261a14238821319b111c662b8471181e16dc20f8093049e43c23d6c3b50d0b317460b8c790426107c1278b38875b0ed465643a394e227540558a228723272c50680ab140506d61098c5c820b02cc01c8001000e13ec19f815b09de05740d180470826236c015810510ca09c40da8391217e196433783a31902304463c83bb083e017c3b843a38b6e093c60b83b5183e078c0784391926624d41fe841f182d06d65f88be7083e093c49a4105870e2fe465380f587fa2262059c86518fa2fec01c8001067e056c19c815d04e2306c1278885110200ac02382410122084c50e4039807202cc5ed8007000203d434281050b3a19bc0da81e103da07dc63e80910f5a327a0dac0070bf6000407a80390d0a041433785b90cae0cfc7b78007000203d401c8685020a02cc19f833910b2090443c85b9192e05740ad81a500562f6c0268b98816702cc34281b507220ff44a08bf887230e8c65341b5800203d401c8685020a06d4003866f152906d633680008167001c00080f500721a1408284fb09de02cc0da8bcf082616e433785fb03462f6432b8391083e2f241378bd10cda26145908c3503be2f521c8c66f0cda2e7a0dac339067e06ac1208973000102ce34280b3077a0f0c65340b3800200e400380f50d0a04142ce80b317f206d40f081ed03ee2fc45f78c1517e906d602c85b317ee020c3b18fa7200e))) (q (q (ReplayFast.packedGroup 6 0x1d4162470b80fe0ce419e880105c608d4365465f800e0e4403f870a837f01fc27d833909de0cf42ca83910ede169425c8235009a012c0df841305c6197c385c7a30fad197e33e865f0e16423a3ebc7d717be2f440f38bd48f471dbc25c800f10a51dbe1c8807f10021dbc5ea87a30fde2f7a3b7c07f072220043b787ef10091dbe03f839110021dbc3f7c67d0fdd20064188bcf17a207645ea47ed90021fb45ef47ef8b8a099c85f47d78fae1fba418c83103e2079462b483198ee076c62d4805994607d462d476f83fa1dba400c8011902076c636480183d207d462b47ef994607a463b47ed97a207745e747d783fa079464047a383e607f45e7476f97be07c463643ad875a330a37dc5a5047e070203fc07f02ae13d42778159011a06541ec83db0aa901fe03f86fb008e1dbc3d18ca318da076464047a38f4607cc0f38c568f47316c0ee8c768edf003c0218c6300011bee03f87a319461dbc37d8c6d03b22154640476f80fe328c3b78c9303be32023d1c07f0f461dbc3eb8c7503ce32223ebc1f903c631da3b7c06b0edd1e8e03f86fb0f4607cc0ee885518ed1e8e62d81e710aa315a3ccc40f20591dbe8738000875b0eb465d47538e0e43b237dc0470971197e33e859d0c8101fe03f8043001e0ad41bd80008b6b0ce427786430c82168c394408f82b605742be857f005501fe1c8808f010a01ac06c8f77192601fc63a408f8b6a16940e184b9011e0702229c73107f3170432b408f847e0004169808f09de13e424580d903920004033806d067e01ac138805102ae056422983f90329072627d84ef08260004033806d191e304c5f98c8b191a107c0e443f98a860fe22dac08d010a0f5c1ec806b18fe16d425c8ccb03c632422dacc6b03ba332a25cc2351ca91256022811e8923093407481ca872305640ab906284a3274450f80ab149d05be3eb9000800f001c66a8cc481c30cfc19c815702ba0314064804b048500ee0ad815d034a01e401540078076001c6028433067e0ce406b843309de13ec2088007180a055c0ae80e100860312070c15702b22f840709063194903860708c21195e05bc65e83b500be00ec637843309de13ec2088007180a055c0ae81f1028a04ac61c82110092032a0b7c43309de13ec2088caf01c2308401d8c6f000e3014066902d0422010c5f083c300a604ac0ed81f503e2320c667816f194904ae2cd80410f324002070c0e1192a0564076c26901cd038601d8007180a10cc19f833904e6035e12180cd89f6055c2778411019100ee0038c05009610cc27784fb082240b2003c0a5007630840668007190503360668be1038e035c01d8c2101c207944008ca5092230e4076806f027e3142076c03b01d9038621984fb09de029420b87ed195d035e0668be1005e31bc06b8ccf078e07d40708c8300ae034404140e180763084052800782ba0564038800704ca038206bcc6f195e03345f0802f007630841e180d71c3e32543f287a30ed2320c02b81db0105033601d86fb184100ee21984fb09de029420b815b02ba024c0668be10256320c128841f197a0e1c2e1806d1f7a32bc1e9803b07fa333c6f487df0ede02c41088391112a00aa1c8c157008e20141c84251886613ec27780a5082e32bc0e4c3fd150104ae0668be1014a01ac6318006819b10cc27d84ef014a105c19f833902ae03340958001048e01e432f8cbc825704ac65280cd10a601d40a18c5082df0bc42df84f509f201e41798fbd1f6a0f3c25c412b81260334017825100a6033c27a84f902b2072413382f10d060bcc62884bb197a05bc20f87f7092a1fbc578898f02561d4a066cc8310620332128c37f195d03360e48eab203a03320e4c3c3195d03360298c8310763144017833d1d561d8c3b08fa7200a0724633824f197a325423f904f0b6a333c06682fd0b8619dc38385f1195e1624128483b990600bc029883b10d63aac3b187611f4e42042ab8251195d21ae1de83c7197a333c8298ccc9077320c418c1e5100207840ed8ca5192a31bc2d0867710ae1c4466641c981d2072232fc41f0cbd20160ee8c6e9003320c0f48cce8f7b01cc4864797877a2c0a3a7c5df200d1c262c581e90bb11bee03388648ddf324c1df8c8c8da70f146554685983e0eec60c468380f221aa32fc9d9144e02ac54045979f02278a252c13118990fe61fc8c7b03c632ea229cc1f03c630421fcc4531986107c1fc445383c60e5c63e43f982ae216461b8ac302122da21cbc3bb1bcd0ad60ab8159032506c60d88c7503f632020d8c1e103d2324a079c1b101e50a2639a8a1a836305644f3800109f60cfc27781b100d609c45028a0f01aa104c60b8be70fda306a0d8c037000219bc0ab8159220e19642a1815713960144007815b141206c4503811d020e30ac6198c0b186e0f1c3dd8de7185201e461841b186720c741be40f382ae05640ca40ad95c6300201bc001001e2f4c01b8bc900e202b419c833f01e6091c1448be1178e01cc5ec8bd11bd62f3c0d890690f2d0a266f58f7a81e702b400080371792036403780710569036600e801f0b7230d2057c59d0b7203ca056c001006e2f245e380ad049a0362056cbc917a62f7c0388bd103c601440398bd90b6e072c3d387bf015a2f8400780af032f19a414340d982b2039a01bcbc717a60004007833f019e00dc5ec807917a2) (ReplayFast.packedGroup 6 0x3143cc80c30126084411f87e50426037a049c3f5012601ea058c14f02e602c43b1808300a20a12058c66b014a05cc00384fb02ae13d427784f902ba3e9c7e382c71ff60fd40658211047e1f640588252858f05cc003815702ba0b163cd828b847e030a0a7c00702e6003c02582c5029e0fd41458fa70126329c03d8c5d0cd62b2a162c04b001e02940b984fb09ea13bc27c821105163e9c7e387d904a602c462e428b850a1d8c041428582ba056402c805700a62d0a0a7c157019102c62c7837f02e6053c02c85af010640443b0905d200a20fc1d280b10e361c745e2819f0e9501be0b98007191a01642d7806f01061d8c82e8fa71f8e20fc142828700b6176432c85b4850f0fd42078c8f1ff6322a142c173000e084411f87d918b1084e3aa87d8820b084406540b18a6216bc2c787a5200e0fac74040ada05a01ee2078ca880df00d46454031801e2192017c2c50dde01ec01880070bf600040378071058a01440b98213015a2fe463d8c49005e02c2056c17300020144162807b00e201bc00385fb006202b4109810502e600bc041876120ba03a441f85af02e6440c0b98c75088e31e2109ccbb18023204627802f0b6e20740418cd30ec212441fc40ad8062001c2fd800100f601bc03882c502e602b4109828519763204627881d07f2334a142c2c500f602b4000805102e60a143d5905d0b66020a142c173058a01ec01880ad0426001c2fd800100de01c485f83f9050a31ec8278c48850b000403d806f00e201440b98287050a00bc0418761200a0a2c3358c7d18962074664428b98861fdc64c4213800201c4028824d042632ec63d8cb505161052109c00100a2084c6008c81005e16dc70a421380020144109828b082a31d43358a1685170004028815702b21e9c3d587bf20ba020c0178bf3032619ac1b7828a84272fec63e802f12361052056c79719860efc65a4031800e17ec000807b00de01c416280510ce2084c018865900020b1400e801f00fa05cc00381571dee161c2d2862d07c21bbc0568abb15f202ac58d4213800e19c432c81730b82084c142c173050e00bc16382851902313c40e8cd2858f16ac1df80830ec24174802883f1d5e30b46208c4b10a23152143cc0117da2fc460483bf103900c6000807b00de003c143802f17da050c0188bf4850f05cc0008051058a01ec038806f000e19c41098287050a428464042878cb20004037807100a205cc27a83bf0b5e020c3b0905d01d220fc2ec87310b1a1a1c642904f18a5084e65d8bf918f6312465a802f078e02c604187e30ec101ee162821300f602c465d4197867213bc0908ac481633064646817317f2001c3238eab0ec203a475d8c7b0eca1efc2d28001001e17ec2e28197191a05cc0038cb50cd603cc50b407b84260004028800f02e601ec1df85af016201d4143802f010640443b187610eca41747d390050f7e20fc229805100ea30343fb8c25182616bc00385a5003e05cc2fd82c7203e1c043d24453800201d400385a5001e05cc20f82c71886312c2fd85c5032f19c432b824d038208440cb42c780a2001c2d287f7058e32a400f8173000e322c65985fb0ce2407c36a8d910cd22cca163c1c70bb616bc00385a5001e007c0b9833d09f2163c7579007208219641fa86fd058e070c16a84530d2204ba229c01d003e0ce427785fb0ee90b1e3348c88850f16bc1df8173029e2f0c5f382870ec61d847d39005109a0e942118425083e16cc7448bf6850f2fb437d814317e902c62d98001077e01440b980830ec203a40589103182102c61df800100a205cc041876101d20cfc13880b1220631d2058c5af02e60efc808841f000e13d475d8c7d0bf619c422940938b1e401a03dc00100a205cc6498c01183e00bc14280830ec203a403d8c4f00ea32042db82c680f7001c6498c1f1802000410982c500fa04a403d85c50126093485f86710edd024e003800f050a171402885a5003a007c04982110381024e00385fb012600bc0b9833909de020c3b187610eca1db480287bf01621fdc14383f519a619643bac1210c79084e000833f0426074413846ef850a32ec323c3c5194d0a161df877484270b143b78285204200040288173000e17ec33882130dde324c64580830b1e1d8c7d390070cae0fd42b48eb684270b143b780070ce205cc5029021000201440ac87a3015a2c0456c82130c8e303a3d1c2790cd232ec6368cad077204aa3b7c173000e056450789e7140a03cc06a8a171826307c3358c1a8ea7280c13c8a168e1717ec2e186710cad1c062c6868718451bee0418eab00610b160008073067e01e41388173000e17ec2e186570ce203ca0d8cc7d049e306a0b9c007058a03be06c86fb0e02169432f8001001e03bc0e182d3036201d40b981fb158230da0b9c0d90df606c4380865f000201d40b947018e02324c0fa8c588e0307ec0f68c6c8df7036403f803717a62f7c32f81ef179d05ce06c8c43192607d462c85a50cbe00040078b4d027e30aa077c0ef03fa07ec64440ef9096324a06cc0ef02e6197c06c80008cbf012c37d417380fe05cc5e98bcf216e01fc0f58bd509ea31120b9c65f18b205cc85b871118d5197e0f881ed191242dc3888c9089733dec63a8c5903b62f4a162c0070cbe2b14162867d0b3a01fc2dd87530be2200438084b9009a1c2a162c853003e)) (q (ReplayFast.packedGroup 6 0x1c19f815709ea13e40ae80c3018a08441fa862701a203cc035806700d209c41fc84bb000616440588125994e32a463c8869182d03ce0ab815d018a0fd4061821102b6236c079802b029e163c05881250121053e65481258cd622d2079c86501e502c602080b081a33164645804101a103ce0d2812a811f016c0068bd917be0f842d7800d006e2f4c1d9808f17ad024e16e82bb1bc9023e2c78007081e05cc0ab87990192012c1088bcf00b23f1c41c903680df001c338806f00b60f82037c3d700de05cc003800100ce03ca037c06f000d01ee0d88c8e80df010c028405b800e19bc03d80070b3a16e46ec85b9000e00341ed8bd7006e0ecc0b9815702ba01bc049805a80df167456f405b97aa2f3c020859b09f6056c19c84f5067a13e41708be3056e1e7c7e486f505ba11bc0928bca80b301042cd900080a3055c0ae80c30c660312006c007001a01441d980ae80a3016402d8173000e05640cb808f0cbe3184653806f00a2014c8158c1882570cfc7fe406f8066020c3b18fa702ae0574095806f1ca1023e0cb823f029e0e1c02d803b067e09c411f808f001a001c2de90b4847f0034003838700b600ec19f807304e216f4859405980b216cc02c8033006a3174003805b01bf055c0ae828a80b3065c003800d0b3a05cc2fd866f0b72094c31e863f07ea103c108823f01be001c20785b90cde17ec02c81730cae0934142826f025632a460b841f141d0a160b98059010604ac3b08c7901d2126a06fc05900fa037c62e80830ec61d847d380e9200e155c808841f0cae303c126826f0936315a129c007032e016c0ab815d018a18ec06141b3803e409a0cbc007001a016c000801d0b3a16e400f85fb0b0e19bc19e84f9216e065c34886a30d3e070c810863e832f00742ce85b9003e17ec8554105803a007c2ce85fb0cde16e42c385ef09ea3fc2068c173000e055c0ae80c501860fd4108823f18b2166c058d0071f42400203dc0af000d01be1fa810480b7003c0008007001a16742fd866f0b72016c2fd8015002e065a02dc63d017e18fa02ac10d02122742018c3f504220322017c00f1f85003603e802f006200341df83c5169e1b4c65380b1001e012416c400d806200bc0038cad0786330c3cc8ccb077232ec0078049186e04fc0068c4e806305cc02d8c93195a00d402a8c8100f632ec03785b700ae020c01885650ec101be02d80551902015c017800700de197c636407b80b601546408057005e324c656803502e6001c0ab815d00f6003c039806f183e020c63687630ec208fc7d380e90196406c1fa8fe480f70e1c02d802f02b6057403d8c6d015b068c025802a80f700bc02a805b190205cc02b8cad006a020c3b18fc71f4e166c03786f5036601240868c3680ab016c017807b070e00ec0248c37028a02b465180550fd502b602d802f195a01ec1c3803b009631b42cd803502e6055c041812b0ec608447d3900707ea032203dc00702ae057465d807b18da024e11f804b018501ee02c8cad00de012461b859b00b200d40b98007010605143b1876119463e9c7e390050dea0b740d9846f19a2332c15885a30e1e1b143438cd30fee1faa037ccad0b3600d40b9815702ba020c095876304223e9c75280ca80b700bc003809300b601bc01780ad00f60e642b18ca880f7001c03d800f205902b602d806f005e05cc00380ad01a2003c02880730f32323c1438c7c81a302b402d806f000e034463e805704a605cc1428865050f306c48d8824850b001c068c33f01a1094e003833f191e03467b7870a81631e6400340ad805e01bc1c3803b0096012403c805b02e6001c0568c271866103c2fd8fc10ce2302c029812b042216d2056c17300de00bc2c7805b015a1d8c7d38fc70dea0e1c01d804b0b1e0a12056c5c900f2020c7e080530f42306a02dc06f005e02b4058800f01a2016c7e08252850b084c61f42538cd6012c024838702e6001c1428c5d185e305c2c8805301061d8c82e8fc7107e06cc2ec82bb0b5a32c41298cb2850b19ac007804b009205cc14287e51f4e1da441c80831d5e014c02a85ad181a0bec61242858cd605cc14287630106014c02a8c0d001a3072142c58f0dea05cc7e38285107e41740418053181e084c60542859f8e163c37a846f02e6001c75785dd0b5a1bac1428c27187a06cc15886991876168c819428582e63abc2d68fc70b1e1bd41c3800705ba084c6398c7104a717ec34385a3203d016e01780ad0162003c025804902e63164645805b1856053c609805301061d8c7d38fc70dea084e08681b2829f056481540d18162003c056806f02e60344041805700aa31040068c7e81a300bc0588049002a02b403780d120ba20fc3b18fa7070e05cc0038c7518f230a433585fb0b860b747578c850b5a168c64386870b0d03460b980d0816302b40378387005e05cc003815b02ba00ec05883f5029e084c04187630ec23e9c07482871ff6317463c81a3104a00ac0398c168427056c0ae805100ae00ac0d18c56829f00bc05680b100de0e1c01d81730426053c0414213800e0fd40b9876320ba3e9c41f82871ff613b463c414f82b605740288877005502c6816802e815b00bc0038093806a00cc32f8c5c80df00bc0b9800702ae05742fd806f012600b401a80ad0cd60b12056c0ad000d024e03e8173000e055c0ae814f0162) (q (ReplayFast.packedGroup 6 0x14fe18c8d72827314fc09c81888f43165410d479f83e63b6a3a5c7890e951e6e6778df903e237823cccd1f1a1a07cc692421f8f0a1ec410f47978a823e4a3bac45f016314cc05846d38a1a1b4a3b6c76d1d1a335c69a476d8eda07a40fa8e6e8ee31dec0a6476f8a1a0d14369c10902cd0b5e033806b04e10b2684e85410b821b4a117c35b0a4e065c70c82d7059208bc0ba476d9a1e077468e4769851a0df23b2c5bf0be11d8e0fb81fb03c23b923b0c3511f0d1d561db8d548ea70a9c17e474b90ce1c8a38dc35b0e351c766758cf103e633ea38dc1b90b3e0b82387c51301be04246348ea88e1733fc3908cfc8e130a9c36e82fe8c971d9c3bc461b8dba42721d6c52107590ebe1d7864a8c330d7c32345598c36156430c47018dba411c39446fb8d5e065a02dc64900b51bbe3188e188da73e4c090468583560b82325cbbf0e822ef2323c62f1fd518ee1cd8f10855306a415445f388023c9a2eec4e91add129e06084a68bb71b2484e4225971a1ccc5c74115822a08922d9cb57031101c603880e48b573a842cac7b10f0915960678420847b0d6c31681b9049105c60b880c1047912ee03a81d4896f1afc17141118222045401541b3854e17b425d86dd096e3fd4324864d213a0bfc18081b3203e00a409e45638d7e0b92208c6070821155e2b490ee87930f241a044ed86760cdc17042ab85561a4225dc2ab0d463f9a154c2a9005512de359871289531f9c1b68e48894f14940ba433d8dce0cf2252c3ef07e2083a066c4ef09f6033420b449b809637aa248c2ab0681120e1a08f9d0412161a238c7d306e5114e3468586881f103c22c444787ce0f740368fb4888b08141ad800d1f1e090220ac09d041d0f5e1fc909c8793082432b43af8e6e1cec5dd43ad823205d21d0c6550b0d0cf6371858685bb0d84060824685b3161c03781d305fd09161228249040a0a72163c7d10f650b16325864f0b0d0aee1da8770820b148408242b78b621c22145c4df1d450a1e1a68ec8850b078c3dd40f1878203c20a7c14f075905ee299817a84a70d24411415583ea2b2a04ac155012904ae1a6812a815b0d7c056409386a2024a11fc0411ca1084e2d38f4c807f00fc16e41cd8b860e820e5c5a10385072602581cc836b0e1c427406380c61fda0d8c3591ce5065e2938eb280f301e41d7415d90261cc2095c5111e7d049628886cf1e7d041632f85a5038603ce08b817481bf142c084835102cd034628b844f0aa902c67f7817c815f14cc098817c815b1abc39340938a2605a2047c63b1fd501ee2a1819a80df1b64855405b8a821cc432690aa80a3168c09740498e361c743a5403b80ae105201cc5bb0e0a17d201bcced03ae33aa018cde11bea076c677402f82b60574056402da092072a006c00d005e00b45ee402f81e605cc0ad815d007200bc0d28879005500be01c800102b240ac01c800101e6001c06f802f076603440ae833f02b609c401887e911022214015403182e600bc1d9800701e600e4000879901be40b41fa815d02ae030c10880d100a2056c01b8031070e0f4c6568ca9005619ac4584039805a05cc27a84f900da01ac0338069096e0cfc1388159140a279c509813100b6310a017c02d192200b4017800100d60cfc0338271009200ec03684f509f201a425b8159007229dc02dcc41049e3032024c06d09ea13e403484b702b2290425289ea807700bc0008105000d00be079802d000e13d427c879901be00bc46d806d00d6019c03484b7000600dc2dc8038806f05740ab80c3042240b41fa800701be05cc0688031024900be079802f010d00c62cd80b0805f03cc816800702ba055c061862700a201ac033812a805b00b402d806d07a201ea016c05b070e00340b9800702ae00dc5e9802f07660f241e78bdb17be2f5c335858f00de00ec016804900962f2c5e7809317c6168c01888390bb216b42fd901f0d0e2f92018cfa71f8e3fec018805880df2f5c1e78bdf17a60f245ed866b07662f442d884831d5e2f2441b807301d2170c3de8fb5049a12a40e58061179900be037800d000e016c0178bdf0b2a2d3a017c0370b3a16f401780510be501be006800700de02bc5ef406f801a00dc2ca8bdb17ae2f4c02d81730cd6065c2c7800f036220e42ec85ad0756129c5f2405b8b2a023c006806f00b600dc58f8bd70b1e2f642d78bd302e62f6c33587a51072065c0d8cfc71f4e163c016804900961bd45e58213179d065e006803702e6001c0288b1c811f01bc047807a829f06d465a83b71951023e2ca805b00de0cfc0ac806b00ce09c40478cb5183206d4059408f82e601bc02d8595011e01ac19f806704e201a407980070b5e053c60d8c11181a0eec335881d184a17ec1fc805117ce03c460b414f80de016c2ca806b067e019c138815901660edc1dd8ca8811f019c6468c8f18260eec805405b8b2a016c65d800d17be324c0378173067e330c03d806b00ce053c342827110b2111203dd0e1000101be02d817302b605741d9806f011e0f5c079807b192632ec661814f032e32040d2802b10ca11c460f4197829e21a45a8414f80d6019c6408869183d03ce0078043000101ee003833f01e6037c000806b00ce09c40b9800702ae057414580010392019c50b8a050cd601ea079c173067e03cc00081c9204201ac033875304e22812079c3b302e6) (ReplayFast.packedGroup 6 0x282a600c3bf18152fde22780c90cea11446068c090b8604b4826801910422fdc6008dcb0a9a128a5fbc3c51b7215345fb84a2981b113c33884510866288c5398a7113aa0fac606861714fe06c452f827f1415303628884090ff21e240954c07889e0324228906b180e30262a98dc0980f114422786790ce219d4064906b180e30241df8a0a981341ac6048dc29817154c6e54c0994160ee46dd4c07980e373c6d58dc303da07dc6ca8db5042636ec6e883b90e42449453f4c0783f6154c6d4484b90962ad430b8a889097184c3088a8c805b16c401647b381aa1eca16ac2d510950f261ad8f89079130160d6821e97fb07646904bfb97a243825fccbf91a3235140ec8d2697f32fe40f881e51cf92fe674e81db1dcd2fd60fb81f11d1d209600d882497e705945f8c7ff0a892fbe28b90750aa92fb61ac872697d3146c0ba4be78ec242c40be4be584a642c40574bc986b2191a5e3c5070a02276c5e48bc713c22f944f18adf0e8a274a5f2c507178e1cfc4f04be38b7a41325e3c507179214044ed8bc70c5e236c4f184ff1cda1d0c4e94b0381aa216a254c0d509511c7638e8b028fb30d943ec4709863e1c220d9c31f03650e5e02f839695ff0d8c57f4be186923b3a0e6c07703992f7e19f800d0c0e0ce41234161876a0582092c34d02492f6e0f781d71ddd12fe25f876297af35341e08d6697ab34c40ed8ed697a70dac057407580ea40e25e8c019001e030a5e7c1f503b63bba5e6cbbb177b35345de8d6697332e646b381e31a4503e607c811e9797075c0f68d20977f068c5df4bc98a0a141c4f243ad86ba0eb25dac4bf17692f1e283850313ad2f161e28f4a969f056481141f983f22d3a5e1c34502d12eee5dd8f5307723d8a5dfc1a704852ef61db8d5697770efc1e28f42976b3bfc69981f11d152e7e2cf85a105c12e660f081fb1de12e461af8ec50e591d8e7458ed903b634ca0fcc7631722078c0fc8d1e97231d8c69281df1a8504461ae82a905c60b840d18110897f12fc69181d71a2912fe0f681e11cf10c6e2d2831a890315a425f42b389020aca241c35b090517ce2f98f32971f1e040954b8d9eb63da41df8d5e96eb23740034b69808a0b9a4e5c6e313952d663c5817c8f332d645ba8b6903ba07d43cc4b7596b207f40f3879896d334440f48e7096b32d645b481d903e21e625b4cee503b6350a5acce9b1cf6079468b4b4f969e3b4476d81fd1a392d3e5a78d3503ce34aa5a7c1e903ca3c025a1c5a11fe52bde51d82771449213e5a18a37109e2d3c57b45758aea15a435f4b51949209ec50d4b4f84ea28225a6c2e30d0e12de3dd84b696872d0c50e827f14092d2e2958496968709dc13d8a02909f09d451046a18d42213a46dc51f11b5087e0558613043e04aa59ec36d015d2cee0cb8dd31c312ce670d86c70729243e277890f02e52c7e28f86b70e512c7609887bf015d0bae1a082eb04e12c6e2ce85a30e252c2e2d386c090d3382c6fe416380420ab40b147e382ae0d943f147bd80221ef2229cf9308a613f238ec71d03fa21a2581cde31bfe07d438e4b018352009c00e813d06092bfe31b86ab0e4d1f4e0ac87d295fb0d6442b859f0b3a1c9a57dc5d11d35129e1b084a681e714841b080bb01e52bd60ee8d6095e343ac022801b0245051e0a3817c95c70d644b94adf86b2247a56ac04d04812b2e0868ea885bb18cc16e4ac98f860afa41ec01110791e9e05d817484ab1e343c887490f6e0a843d38254958b0d8c5a54ac386c60d02560c51d08312af612085fb0b4a18f24a0c3491282059a55dc09f07e52ae6312863706790b260ac8f9d05921caa072c02100360392164c625059129de3c08252941b0d040d582a113a30d2408382bd857a094a4e5c2af05fd023e1b1808e931f3e540b3497386420df248fc51f123d095e19882a104ad25060878008926b0ab418049338c5e1c9248dc1310291245e01180150185242e291890a921f181c73647d39f3a1f4a486c3590e51242e31a89018d561c92002c5231fd61ca431186350009236e35687248f7b003c07245658f7a1e0a136c26905350276136809c84b70cac094856504b5095e17f81c704ad09762d2825c912b08147cd88858486012c0e5486b855e1a84232425f84be0ec212ec0470385096612e832d04b121a60f88dec89ef3edc27b8ff690cf116c04846b18d621a841d048658a26094a0b3c3490a1a043c0b342bd8f061f1415e485985220df2004c009057d2146009801b0109213e35885868e97144c1a8874b0125212e0258c5e9077008c00a80c48743194c1d048319a62199c69a4825801e047a2ccc16d0b31208e00c800f018d207601280170185204e1d9823e900b056484a47f78ca20a7a3f7c5a10b3e0b923f5c5a30c7d06ee0dd82e48d673c0c74182191b491a8e1ae83ad0232166216cc2df0f76070209bc2a70d661a8c16c4133826e04cc01547e986a60df21d7c35f1bdd08961d782251721027604e8eb08fcb439c021801901851f8e7ce87d98a4e055c70c85fb05911f4e2918feb0c460b2208ac52506ba04523e8d0eb21ce05d23dfc78f0f7b1dec0a445998f76166416f46858d261a123ddc2df0b4e0b8a3d9c20109511eae18c8dfc8b2b1e4c19941478f1e1dec0a344a5894a0d02110c59504411e9e0e382fe8f4b186c0ca421b8402086a3d1c6dd0601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc3ec889f0ade134c29e8803113e246445787d906c215f42bb8657051a055c269853d07151e2e29284588917104448c886e87170e2c0b88f9a888b15dc2b78387003e005c2454411882215f42bb8657004a005c06284450f1518f628c8440888b08142be856f002e0d5414682470482181c31e8975088a070a3c5c8b5111a1e2c39d88c08f171e2c28c886f915e1f6443c478b911a22d444f878b115e14e4381874111751e2e3cb8fde882322d4047857d0aee195c44f878b051a104443788ae88230e2428b8441001a154c208478b8f1622bc28b879703251f062a78796891717c43e042b387120e2c06d82b3091524161a6821702d1200e401863c914f0e2429280c10825228e3098286913f012444cc8af0fb2121624288b491230a3480648878afa15bc1c4881d08260e5443fc5230c7d21e643c89650e7e25aa43cc7450e8626ea3ecc61b0fb121d645a886f8e722302416c1451c251ffe28384548f171e2c4b2873d13811e2e39c878a8fb3442402785430052007c44686db027a06541ab857d0aee1b7419089730606099c32b478b8e8a25c2381cf9306721cc43818728877f0efc6a545858e0a4272027c585009e0dbc0434675821a14047544585809e0dbc2a185850f1619d43ec819a8ceb19d4027479782b21e5a3c5c04f0cff0dbc3a6448d8eb220b42a240f58a3a1f9a043c5430c36066a027c67f111a021c4608359113e14b443c890f01ea150c027886f1792123440f888708ab15143ff8be081eb21e42be856f002e00941498291038221fc1078341054e221c0d686790121021e482889f010e22641f586db114e14b42a18387003e005c042887901ea1154448839b0102355207ac01f002e021407a86db114e1334451845f0a0a1c642a288270f9e05440a9886f031621d207ac0f5138e2242043c89f0a86021a28ec78b0a89021e1c3801f002e021c2268b44810f1b6c45383870052007c00b8087112203d41cd84d10a3a21e40408bd90f2e21d409e81311a0d19fe1c3801f002e10cc33f888d120e227c21d8891168b17b43e0490797922304482c7351175232e0ab85251f25216e1b68be48cff19fc44c481f863a1fa233fc437113d19ee08381488b031f9c1f580d5086e216a246c5070a06232a242c73f1175031e483873f1209013e2938365070e007c00b8e19032e031c0ba804f0cfe19f404283e10909013e1b2804f06f912160148017112203d4242848d0df6048a027c1971c320d9429380c702ea15bc00f80170b02207c07a808511220e1c1ef867b009d2be63178e18957f0d8c318872690bb0d8c42e4a0b82ce31a423d49c78bda013a4c9c081029926165e981310f7d25e621c8e0c92ef18c4736497586b20df2063c017004a2f2437780c692730d940ba42e386a60b8a3d1c2a70f45122e28f848a907f3a4473f81e11a35200e0ab85271f250b8e153831d05c519d63a1873d138d164e0848bf28093200c2c980488a9725d44bb857d0ade25e431e860f000e1102024c675009220fc28c85770ade152c27a83390e52442c3984925803e005c81680008ceb1d54024c8b501ea15f42b789250cea152c31e8049000d24962be856f0a72155428b863d116a227c44c804908723daa48cc1570a36110241fc38710060f8c00f80170109200e07a88908eab146420e46cd8d9a261430b89248d9b183c30889188ceb112c44843758a3214dc2aa40f581ea0ecc36640f5876615bc1c3875506ea03d45dd445b8a7a13f21bac3750eaa19d41c38bbc86eb0dd41d9845b0ea91ea6291872886eb0dd43aa854b87120e2c2a54755870e1d546a68d57076a357a3aac3870eaa0ef41e18f428eab0e1c7a583b91eb50dd61c3837517b91d3e28b8ecc8a9715442a584fc8deb0f143aa46cd803e005c0434593870e007c00b8451010a0f7a2c8c0ff0ec1162e3c1880b08f115ce2a784418a723e4a212c53901a10e962e08673217d0e3e2b485730c810aee4c988ef01aa24e215bc5191219093e37b865b21e507ee02386cc83c7017c20f82ba835f017c20f8ebe833f117c2208ea880bb3e942a24059809a3932024c8c10c1e226201ec3fb0b261d3c224402d889e19d406481fb005a1ea4672402d83f6113c064802d0aa6338a016c44f019207ec41f867108a21964130803d005a2fdc0248dc51b4636f42d781e30b1e176402c88368093162c0648bf70aa601240f185b10bb220dc6e0805983c6019c1c78011010d00b601e845104c2113c06481fb107e19c45fb844f0192196402c8da31af200b42c78dbc80b319642c580591b3a35d4016c05d0059016602c85531aed01662c5865900be00b4024c5531b3d00b60f1824f005900f62288261089e03240fd883f0ce2196415b8a0b17ee2be401e85531b2500f62d78381019210cc0cf81ef0b22176441c88371f4e3f1c8028049007a08546018d7900be3afc1d28423084a36f402086f51cee08fa01ecb45157e2d1c0d7900100b20fac2888349007a200c2024af9941637146c7821503de2be25fbcc09076e154c6dc4a0b80d6365a41fc67919ba1ea6228808c856f01ac13787a883f7113c06486750ce219e432c8c0703f636ac6cd8dad056e0f146d342b783d2015c15b883f20ba020c01a8da683f7113c064867508a22fdc6008c0b03f6282a605c451089e19d40648bf71802301c0648da103c2) (ReplayFast.packedGroup 6 0x1cdc39d89b6842b212c4d8873713650476293893881971ce44b040c5802a069c00e81a9004603141ac887f0682003400086071fd6032a062c0c5034e00740d48377042d031646288a7042a0314491892b023a249c35887391241047649583530ae2160c37588750d820472062c0c506a624ac2b885830d661b04493887902391ace2f68088818b06940d180c4823b0d4c48883570e6a248408e886f062638d210ac8c5114e227c0d281a310ee01241ab83530c0e245c10a808907b217b41ca86b3137a184c4c446b38c2e18444c04089802a007404442178682055c48b8000842b15c42c181a30d82236c10b86b3042a23fc6c546b38c0e068c47f86b2842f068c10c82171d0623fe39086f91385236e46d8219042e3a4246dcd99042a36ba462c89f114e0ddc43d8357002a008c43b88c50186236a462c1a50346086410b88c491b706940d188db042a0bac0ef8d8691b706940d18d9b19ba076c6c448a7834e06a44538340916b22d44e189510d322692465c1a503462ed245ac8b512921a544a6489f801a232c7ce483f907e227c76f81db1a710ae61e082b8919722bc43b837703460694024857f0ae22fe4337863e918b343c17581e51cdd230617588bb9a56076c76848b58d2e1a6c4d048af802a007404248a7802a007401181570186000244fc1ed03ae34a208ec015004e064408e400980121d8244cc61b03252236225855485930d8c164488788a2155241dc0150046030c047883a90ff055c1b28f9c90f3249c43ac9110d2e24aa437c911020e2312431c84b12da1cd44b3484b8e7a1d0c4e146d58db21b542bb88da903b08140ab836106820ab41578411016a02ec015480388722c1a3f9c84b144a28bc3078a32828b1fcc6848e61028a38423f9c7f31a02050c71847f3828204fc69f412f825e09c23eccaad086e2a52062c04911f5003e00c800f01891f062b287608f7f1c6428587cc8f3f1b94370848a80af3aa402b80ae882308141388f9b082209023cbc7bf02f91e2e1af87288eeb14e428c874f82421cc2397cb030fcd11fe286810f141505be098877480af202c3c740338066076c02b816f08fd1c0e39484e909de1cc47ce806e8d9b0c6c1ca46b786c62b1457f872b0c4a122a090c5c10e5617ec09046b18dba0c8a350c073075519162fd85c30915190e48f88db066a3f9c32685768c83117c29584988bfb14bc5ac8544822317f404d83f2802f005c0884483802e120a31ec01717210aa600b82a88bdf005c58f45b5802e1a822c3c017157104ce00b8132800b005c0024137802e04da1d0c017074115f600b86b080b7005c02d433d802e0cf2037c01700dd04be00b812e80a3005c02842c5802e0b120aec01702b915de00b8ec68ae7005c77b456f802e3b122a6c0171f71152e00b8cda8a8f005c81444d9802e1ada205c0170815048600b81208917005c2c3402b802e00aa0c2c67d030906be1dd8e97035d05960848164890b243c1a0416b86a202ac0b5447186760cdc16f44458dba17da209c4130c851106220831306162c5a220cb09062e2c3a208c0170b4a04ba017c017005e00021c5c01320a10e2600b89cb07410ace40587f285170c747e741ef869a1b4a0e0c31d1c39013e0278e8f1d3a07dc68c404f809e35140f68f02809f2fd40f58d368093218c02481eb03de075c7724049856607643cf40298bda1c5a012c3bb078e352200fc09117962f5200bc04f115e246402788af00520e2400b844f0a2e1d3c20986331039005e014856f003e005c1458025009219dc1498853038223fc042837b0f31012602788af009224942b9438783da075c0f78d24804b0e1c145804f115e01240148017004a10442a78549018a1104149838a888315f42b7864516ea3e4a208c04f115e01240148017004a15342a38679018a0e2e00f80011f250e1e02788af009215242a78029003e005c0128d131f26032c19c80010ce61caa175ce711d06078468842b39da20774780428b809e22bc0c987c10091053e22f810905161f3a063c47117a5013e027802980520e2c44f8017004a226448c80c70186053a063c5190c7a0ce43954029913e0e2c2be856f0c7e031c01487d90e0614e4457402980520acc48c8879115d0ace1c5857d0ade190444f8485070e22ba063c57d0ade21fc320402980520e2c44f857d0ade0acc06381b108821902063c2eb115e1f6444f838b0052031c15983590fa6136422c844485672074245814f8a72153c2be856f0c7e0e247c98419000e1b344e0892d0c26262a063c41100520e2c44f814f05662b7c487854b018e22ba2a5c89f0566147c736857d0b6a110644f83878aa6221a0a7c0290716227c2be85770ade0e1c31f881d0e5e21d44578515099613242a584410bde154c0a7472f87122b02245c875115d10462a0853905d70654014c919115e1f6444f802909b2246445787d902ae14847c9853d09ad00a60148919115e1f642224029923200a44658458805315f42bb86570a7a150439782eb04ce00a400f813d06f60c0a175c72f0a8214f42be85770cae0d5c0ab8029003e00941be80e3027a0bac1a0826b06090bae1ab815706760baa1c5c57d0aee007c012841102ae24641b0848b0cae0814146838b0f161e5c1be80e305d50e2e0ab8919115e1f6444f838b0a423e4c29e844509ad0e2e453857d1232)) (q (ReplayFast.packedGroup 6 0x130c264847d0ece152c29984d9102e1e545e985630ade269c4ad85130322233a2b7c153070a0e0c3df850d12de064446c45638a66136440b879502a6114c19780ae8a970dfc1c2899d135a152c4d786950a1611da2a5c54b0a1214344bf88d106ca06444ae86470e8226aa23ec4c90986204423e84db09b22674285850d0ac626ba23ec4c90986133c23e85350a66264223ec81102a613644ce89ad08fa26bc2a5880d0f1201844ae876f0ac723442a6c3650589152e1bf838508ee11e43498109032e234223ec37f070a0e0c38c869508fa206a26cc385070204c424c44b986a6408a245c35f0d5e1c02244c16d15aa048a1d6c3ad02320d74351822b05bd1216536873514dd120e5348ab10e6e2aba229c383070a1f32137c5ed089a0f9a038c26f012e01c2205c3590a460e820e5c04d03950f4e2c6869c802b005432143a1802a1d3a1c4c01512410dc600a8922867b00544924309802a1912175c0150f3d048600a8120859f005435b42c5802a1dd215dc015103909fe00a86d484f700541c44215802a18f20f5c01508a5077e00a85ee835300542da41a7802a161a099c0150265001600a8004826f005409b41a5802a0e820d1c0150af9016e00a805a8333005419e406f802a01ba0aec0150589047e00a815c81df00542bb40eb802a15ca065c0150add031600a854c811700542a54089802a1362030c015081500fe00a848a80570054015403780c242ba011c6f30e51005601188db002a22c2013c7e30335008e2d58888802b22bc08f80150c62031443b81a5034612e44448023062a1db417580370e22009a01bc1a7064a0d7c811402790ee047c0d281a30ec5008e08f80c510ee222413f887a802b047c2bf8014803b00dc0f081ed1bbd005e0ef81eb1a19005600b802311fa21dc00a801d06e202143d14023804e008c35886510195009e00b8877111209ec4404023802e21dc08f85790ae2069c2c181a9034608540cc8651064a227c497827512261e1c0778482802f005c01f8023064a0b3c43b811f034a00740d18f9d0002439c25c40238d62007443b811f034a00540d18023010a1db2011c0cb004e00fc43b811f034a00740d180230bda43e42b1865101d600c415d80890e7a2442044c93d01aa266200bc03f090a005a013c03f10ee047c0d281a30112012400b8027019616142f68877023e005400e808b1195009e044803f0d62005e08f81a510ee068c02485790ae208544438015004e005c0914089807e0054013886f059e3f8201fc485007e21dc08f85790ae206940d1821501120124184863f110e22d433e8e90861321dc08f81a50346012431f82e481130bd4191403f90ee047c0d281a3007e22bc3b6403f834a00fc04483090e0a0c0a184c08910ee047c2bc8571034608542fa863f110e0f6c172891706120baa044c877023e15e42b88711042a17d4443889f122d00fe43b811f034a068c7158e8b1db2396c0ed81d91a663bfc04486bf07660f4c78e84891e163c4423a8959007e229c3838f1e8d7f1c3431fc5790ae2160c31f467d90ee047c0d28edf03b23c1231fc215110e1afa2d5c11f0aff069c0d180c506aa090c303800d1f39158e47188f70e7a23ba242cff50dba186c48c4217815616ac095411f823e194424288bd042e1ce44584217823e12142bf8571034a005400e81a31156085c1bd83791f3a0a34042863f1002001c48488fb0c22240a10bc4850d62066208fc11f0afe15e432b40cb9156085c39e80ca842f25b43a289bc8333085c4b0896d0e66259a08fc563090a0a4c08f8199113e22220ccc2150c36066208fc15706c23e72031c51500c5005e2b88015003a160c01186bf002e047a2b1c485117a158c444873d0e6e21e22b1c88110f60804139837910de21c4254889a890b21dc43184850a3220ec0d28015003a068c2b1872b0cfa02143cc456390ee218c2b184850d62212a242c86310ee069c0d4848510c6311c7ce486386f20d8c3fb8294907721fc1bd889906f6212c41d8651052920ee41d88c4909722dc4258888842b218c10a895e85d706940d182eb0f4622ea154c5230e5906de0db82a885ef0bdc1a046d78dae0abc18049398a1e0fac27349338a76064a496c28f1f3524ae28f859f0b3a1c92443c5390a2a17d42f880638992221a01fc06320fe00fa493c5b90b424442356c7331629190e3568642920f38cc09f8d40826f0c7c09b47a384e6241a0b2c50d02c905ae288816a8ed305647c446f587821bd213cc2790f650dde28a8376881b0d543b443cd863e1e8a088c40d022109861e6826084af0cac12b417182ae05c20b1c15b02c516661ae8598845f055c11749258a7a1e7c39849238a7a24861ac874e8d230abc34842dd840a0b7248cc1a5160118c61b18630922f25644b68571034a160c0d184cf07b6259c35f8695107d244649780d512a923f64888015003a09cc47e8085120d24460d28015003a068c47e81df03d607dc0428d0c920f06940d188ff85d6075c0f68d1e91b71d143a0887990f222aa318c631177d23160d381a306c618c41244563921e3e7208fc571002a009c2c181a3023e158a453c9a50e6e268244fc8bd0e6e21e20d7c41f035d21e635888b690eb117c23f486f82b23e72425c74111611b0629189328d6709dc09243778a6e12f42aa4217842e270c3a089bc842f) (ReplayFast.packedGroup 6 0xd941b889690d3a268c28087e311ea14bc3a28631130e18f44cb469d8d3a12ca344c64502fa12cc29e86430d1222fc34ec52106e219f4246468982fa14f432188bf0c8a1d0c29e84b306fe0e14293819706e21f8c349848d12b62394328850108ee24c44038f830fce255a33ece19032e187432680888c8b05f445246439fea26b41668735135114f60be853c8c7f1b6c4d7463d886e09fa2dac9950b570e041c185858a5a109a29ec6db114912ce0be82cd11a6234425988c70e861b6c46b44b3859a234c466852d02fa23441bf838507020e0c29e84b30db6235c39887350e7e1b9437088d911aa03bc1ac840b0a961c9c46488cf0d2610dc23b8585084d15ce1c08383087a109a259c2cd11a613fc282838911b112362b987450e8626e213fc38107061234213417d896615bc0be813104fe233c46185b5118e16ac30d88d68b5716ac461851f0a820e222dac17d026209fc461856f0c361d0c46b427f896615bc0be827f026216d2318c6471371176e40785db1695183e166819a84ff04c4318417d8ade12cc0be827f0c1e18c60c588728c1f12cc2b7817d04fe16d62da836511161d0c3f188eb123e23d22dac8bf0e7a222a13fc17d119e16d4463873d11b2230c3a28743213a235413f88d68b6b230c2a0861b11ae152c2d5c73511b1152e28f838888531504205417d87020e142958499102e1e540a9857902fa0cbc21485030a0a152c46788c7119223645e48adf11aa1cfc46b454b9142152c4b7895306ca247c323857392d21cfc4b14571887a255a2a5c357112e22fc3238adf11661cfc45c4509859a23c421b88e8896712cc43685090a9621cc2b7873d0316222a2b7c2cd1159152e47c82cd136a062c4b787430c362712284c5090a0214ac1bf8385032e1f8c34984770ece20a42a288e9087a10dc4798af911cd142616687e311e112ce16683850706054c299813109b2205c7d1879502fa0cbc40d850111590ace1bf838507060aca202c99b179225ea166c2cd111606442024497870a0e041c18531084e205424b440586461b240308ff5031e1014476854b11f205442898719096614c447444b3870a0e04259440580c222fc7fa840511491286146881e880b0c8c36485330e32054c1c28381070604c425088110f9a144c436416b8d2a05aa159c509080a0acc23c4429870a0e042b94407885205f2166c571080e0b342128896880f15bc2d5818d113a101c1c28381097a21b44528345062e14c484e86510d92220c24b8369102e1d741b9873704ee22fc689887c8adf15bc2d5c5ab080e0b341c288e70b6a1cdc47c86470d820d941af86930c92230c470864d011211fc47545b58b56101c3a088f28b573fd42d544b18af2267428685b488533fb424c44078d6222e2166c4b111663fd43288407059a10a22bfc64d209910a6447863110e62274441843508510b36166857f080e42740c686c9108622941c283810706228444e886d0a1214c40a88497197241b2166c5390afe101c28a85550866183c84e818d108622941c2838107062274436853102a214442138cb90599183e2bf85390a2a155421986510c62183c4768991085224da307c57910e5160e2e382e88adf06342b7457f8b0615fc265856e8b6b15e4468457f8b6a15c42bf8d130ca2183a318c36906d6237a307c8b9110621f42f7c31706d21aca2dac58310d915fe2bf84cb0b0615ba259c453096511f623e88c28b07160c0c688730b5715e4452458b935e15e447c45858ff6201a2c1c4bd0ade15c425e84c507ea04442bfc8b90e6e22fa088c51b02ae14dc0cb8e190c3a193407780cb0d1204441f9883d023915c625888b28adf160c43644b18a721cc43a086dd117110a606a842888fb1434475440788fa15bc2b8847d089610cc2bf8897080e1cec45f440786fe1464164818d10fa21b405586130a22101c3fc8789178511f623e84b10b0a162c3aa88f9031a23622c6c64711e5162e2c284b10afe0dbc23e815f0b1a23e428c858a8b1b1614258853b117e14642aa458b926615522c2c57f0992160c2c245878d3211fa286c37f070a14322c1c37f070a2284286c50d0b05161623e858510e512c623e8873096216160c6886c896311f4439853b0afe161445084c909611616289837f070a160e084858b0edd15fe445818f0ae115ce2298811093115c623e88728a97063c0c888c288fb152c23e838107061d54219844b112e227429a82c506ca0d8c213886d10fa2e3c3fe442987020e0c29a842902fd15be22888b28a9715cc228844b086622fc2b7897b130614d439d854b12a515be2b98451089610cc45f856f0a6a22722b7c56f0ae115ce45f847d1fea15cc28a841c8ae71c640a98385070615fc2b9899d11a2142c06f877f0f9e14d44c845738e3215cc46785130aed15ce2998153070a0e0c3df85728aff146c20e457d80da439a2bcc53317a61e3c7d184d88aef054c1c283830a661f342b9c81109b115c638c815306fe0e141c1850f0f9e1fc4201860f12c6152e0c8854a8adf1cec45945638a2e22322a5c54b0a26143c464454b8e32054c1c2838310321d6444e83810706109a23ec4c90986133c1bf838508fa1d9c2a5853309b2205c3ca8bd30ac615bc030854d118e143408484788adf158c26784c3099211f43b3854b0a66136440b879517a601844ad4563899e))) (q (q (ReplayFast.packedGroup 6 0x1cdc3a0836904ee2aac553838506be29543268649061a04941b98a850faa18bc3c082af02cd0e1607a838315521cdc55585190e822a9c323872b150a181c10b43838d6203d21c0c5350791043e087838084ff063c4fc410f831e03d6552838315560e141c18aab021e023c5428aa501ea2f1c4ee827f15521cfc5538977157e2a44274852d086e1cc42e086490196100a13fc3831556043c07a8aff1426243c13f8a41040a0654561909d0d1e069213fcaa507062aac0878aff152214b40478a8501ea09fc553843f1426243c5e389dd079227e484e837f0807115452a43c981aa1f9c7df880284ff016c0ca410f87062aac5528a2b070a2a9407a8bc713ba0e0c555810f15521cfc5538bc9150a2a4409584370a5a2fc2087c383155603d44ee8aa504fe2a9c5488a1311460a045428523075e043c52a427f8706125c55540f587062aac55287e30a4e27e4297827f14561bbc0478aa7150a1cfc281843f15520b3c548865501ea290213fc38315562a9413f838594ce1d0c3a28aa9092e2a9a13fcaa507062aac3f189f90a5e2a4413f8aa90e7e2a9c5e48a85070a1f9c3288a40870b10dc281851c84ff0e0c5558a910fc627e470c81970b461a7c13f8aa704f206945204383954a1cd4554861b154a1cf4533873515521ce4553827f03290e064fc8a910702284a13fca9106ae062c4fc8a130ca229041c0827f14550e06100827509510dfe2e082a70791059e0b38a9a8583044c7db410f86b20d2456f8e6d0e522a6c3038a130d26043c0b381ad0f0a1e0c3d887c50582087213fc29312e505f6149835512e505a62e38412802b12342b7873f002a0e141c0837f213a1b242e0827f07060cf401f868713222d2c40887811166100c38f816902fa2afc48e812b08090e0e324899484ff05f42b785070a5a09fc2018169085215bc21b889686ff0e0c0b4856f0e7e100c1ac817d0a0e163447388e90a120dfa1c1c56f0e7e0054203833d0c92194c4ca83831275101e2b7852f0e7e100c0b4817d0a0e101c4d58bc912fe18f44c844078ade05f42838577065e04c42b7852f070a0e042034403896615ba1c1c56f0a5a0e041c184b085670d640ef401588fa005426c856f0a5a05f4283827e802b005423e856b0ad205a40be856f0a0e0d6414381df0d26032c159898d06ff14b413f42b38ade05f4283837f070a0e041c18477100e1fec2348585128d00562b5856902d20054278835903be100c4d182b317da032c234894e856715ac278856902d20d640ef80150806268c23e817d0c6e18d4494898701560424159440389e205a423e817d0ade141c1bf83830e7e114c2868bed0c0e100c3f887fb0b6914362b584f10ad205a41ac81df0ade1cfc4cf80cb08d2252a278c56f09e21cd439f89be89e300542b789c50e7226e223ec47d113913664cd80150ade1cd44cb447d8ade10f421b845308fa12ce2468735117d123600a88b888ff17a4340447d8ad615a40b4817d070a0d645e4828703be1a4c065897d08fe2512229c169002a15bc4dc89830e6a26fc1ac85230c6a1caa143c62917d905a60b480150ade12344b489570e6a25bc0be864d0c92114c28f8089055e21743608607122a0a1c4a94453802a15bc246816912d2255c39a896f12b615bc296817d0a0e11a413f8943086e0d7c3238952855f147c044872482d315bc00a87431171017635a82e2802b1b6c452801502d215bc39c847d0ade017421f843d13362b7c4bd898d0a4611a41d7894680bb11f4229817d0ade141c1c2838100ba151436488270e621fec40784f109d215cc24c899b02520abc736890d06420144181447d8c1e114c84e86c908fa257402e85710add11f684e86c908a611f425988be80bb05f42b78507070a0e0402e8b4a896705f42b78507070a0e042148b4b1f4620ac2a2843f112d11f60be856f0a0e18fc2148adf12fe267421f81090a8a202425944538ade14ac296853c88273ed425a8073084105a600a817d0ade141c0a88385070611f438c871f06a21b743dc861b1fea411c27985290f9e139c229877f0f2a1ff44088169014a1364286896311e626543f385ab086e24ec2198983081a104c2ee450d8f7214a427984f10dba411c32686490a191366190895d09b22392286c17d0ade141c1a88383070a1c640a887cf0efe05a442f8827100e122c28686930e46181c34980a502fa15bc283837f070a10642a2847707fe25f2286c7130bce1a4401f448b83521c4c2f3886b007d11f61c083830dba1ee430d90470a5211f424589bf1336194449f84b18fce0354318448b8dba411c0be83850916125c4b1894b121a2b7c349847f133d125e36e87b909e20abc823864d0c9203bc480803e855f0abc650447d91ca23e44798e6d0ce62b8a00ac56f0e8a1cf400a40ad815a0d7c35786290c3a1c0a234c56f02fa059c0878783101612ca00ac6db08d2005430d858a802b15bc0be83850702005435d89ab129615e45f088f30bb61dfa234c4690ade05f40af89a7133e2674258847d213a016c364898d1216125c21b897c88d314340be44658a3e1ca439283350c6a188c0cc846503490aae23482aa8c633efc21840bd8412081c3b540b7816e02f4015453d8db62642259c37f070a140423c42cd8c9605220bec17d059a12cc7fa89a8896705f4259853d0c86191434489c50a4e) (ReplayFast.packedGroup 6 0x12e4181838b218e06f42c68a168acb140c7fa80f50a3e04c429785450bfa209c1b68f8302f6033c15d8a4483771c240dd83cc82ab041c2b2413d8b0204f40aa80278a86009a2c0c13d0c3604f40aa848488e71aac14343ad86a2185c1008220863f297439a8a5a82ab190c295818b1fea42740b4864d0c92150432c85430c361b8c0cc831f0a9603bc14384d30c021a4c2cf85a702aa1afa1c1c18b05260e0c81882f50f7a10820aac00b00aa17fc7208e3b1c4220ac37e81550ee10c7e30d8651063e0d4c18e838308e50c7e32185030a56186c18f8545104e1fec0c58651213a19ec1d680cf08420bd418084738a0616042f2430186aa0e0a09ec543033604f432880dd0a4e192418084378c9a18f2180c0dd0567386432486ef06ae055c326816305660c0209ecff501ea04f43288543086e06cc2e64437886e150c0d9868c827b194406e85431fea04f409185cc827b1a0c06e85431fea1a34091c3570dba0c840be8473208e1924326816309160e2c09e8123104605d2346c503063e17f41b685e48d073fd407a8651086f04a42a1843708e71b7419086b50c92193433b867906061c5c245868318c60f8426844378262173218fc4370d19077e326816303be0c060778fd1013211cc10741b3854e1b740d9831f0ca21924326848b09a20c0210dc275043519ee33d87ff16fa1cd45bf414f901605440a746bf93c62a8443a8a5a8bff140c7218e3707f615122f0c3f90cae1714145452d863a0682087c10f0329059670c815706a6408c40f85ff0ce61aca080c15108be1b4c0b28109020111e634c8aca865340d449a812281ef03dc091410188f20ca408043018e2e0c0417f85e10975136629684d88c3b18745c446b995d61cfc57646b788ba1f3a35acfdb12e51ace2938e19071e18f2220c441061e1b0a351c28118091a763978ba28d232dec39f8b788cf72b3c39a8acc8b03192c34685810b9a062c34484370cf51a3654c8735152d1a264f2873513c519ee055812b0f0a1e043fa88290a8a138c29684090bd62a62325ca310e6a28ca263c4c7175e1cfc5d644c78e721cd45d54221825602ac1104223869e185c38c812b01561dfc3c2874b0f961ec41114029898e00a22c0c52f0b010dc6293837080531b7c19080288b8f171c1f941bb8b8a12ea08dc6bd023606ea323c3130cf519164f0812b145d181642089ce8b8f18141a044f18e8a13c202cc36100b100c638c8938803b007401843ad886e171a112c33b075904ee09d82248c873fd407a463f851a1fa215cc58f057118f61af80cb0e5118c6103820907e5189e3a1874516d5164e28185928c1f183c5ae46218fc6067230ec739170d164e05585928c1f1cfc5ad460186be1ae43934027804e06722f5ca810c2e289a0e2c1c5009a012c08e40e1801a03845ef45e78bb6035439a8a988bcb291c39a8a488bb7291c06a8a9685130a2450c45cd93fe1cd450042318b56024202cc4a701820162011ce190a4e008c11845c78a5a2c1a2d5cbdb0b5516d66f08dfb03ba37d22d5ced703ba3c5215dc28d1122074415d40e18c0e03822cdcec30be113a62749074848f2214123458d8122163469f81db1dc116360f88bfc8b171ce45b345698ad207cc0ec8eee8ad33cc40ee8ee082b715a42e640f782b603da2c2c355040a0a3420680598482016412385a50481121624285798e861cf455b457796be1cd45ae457396e21cd45b945718ae229ac39f8a6c8ae31d0c3a28ab288ef11dc2b7ca6b0e7229ba23bc7450e7a2ad209dc13b0e861d1439e8bc0827704ec39f8739172d04ee5c98735172904d609d813508ed085629182148acf1ba41814547949a10ec52844b3a02a12ca29ec0bf072912ce2598aa088ef11dc05c802a80ab01544ed810714a5147e28f843d086e2a2228fca95087e2a0228ec52f0a5a27d2286c205068114263008aba8a0f04ec09a802a89e31cf45d644d98a5e2ba219ec6210c5a0cf2259cab70d36296a258c9ef13fe1cdc5004305854e0c12246c6390c4e00fa23bc477005503161f880c487ab0f541ca447b8d2a11ea1dfceb90dea0efc7a0447d8bca17ac01f44778a8e028a019c59b006511ce00881230239101605a840488d3278439f89e288cf119c55b873f1569119e39c8735156511564ff873f13f90a6614c8ae288a7112c26483de88270d8c48f406f95fe01ba203c2ad2105101605d802a8807065c34f86ab03490e961b286fb123e048a160c467058103ee34680fb08d908c631b8625007d00561d28014844f089c11883408793066484e4015802a159a1d2c0150ea10e16239813c87070a4c1be43738a2e112c267841c85bb0f742e3844684df1334137427f851e0b720b3c535176101d60e080750515043e293897681eb03d41c18aa904fe299c39b8aab021e15344ee410f84fe299c1e48a2b06860e0c5548737155603d40b38aa70ca229041b4810f04e614e41c2835f0e6229541d2864d0c920c341578373131e2a6a13fc0f502ce2a9c3288a41021e09cc1498a9114561ecc13f416787062aa407a87330e822aac0308a66821f03d40878a2b0792299c0c8816713b90f261c18aa901ea1cdc3a08aab1a262a9a0b3c0f500c22aac0c7851313f22a443f3878d0f02094c40f8a54821f0e0c55480f5021e27740c88a670e6e1534555410f87062aa41a6810f14ce)) (q (ReplayFast.packedGroup 6 0x4da02cc20500b1011e0238b6885670ac403a865105650b7e32780eb08fe0572159c2b3056201d416f835302b2098c81142df8a8604ec1cf84c685670acc0c585708567207c3a6422b8562194403a40318062060203ac22b00ea048e2a183ae819b20b468540758c8608ac103805b02460db4159816506a60c741538131091e150c03a86c90dce1b8c05884dd0bfa10cc23380eb060203340ca84a50a4a166420b4075903e0c7415383530e62070403a84f507160b7a159c22d0565048e09185cd17920aca091c12300de1ae226fcadb0e7e2b621d7c35303660eba16fc2df044e0b62159c353056613ba26cc0eb1efd119606a8a98887b0354531440b8fce1e343c089050f650f3606a8a94875f0f343dc8709034e13d417b4207840e28d2197c45f026214042978153087a15142fe882710520cbc7c1880f0f9a13640bd422d9792043a103c207045a150c0d9422d845a1ce4522422d875e2922115c05b00f506ce7fa81b2840f081c115810f17921792115ca450e7e291a103c2070c4e183a103c1230c3215dc3a18206819f08b41158394813301bc5bc405b8a82016c067861b0132292c52d821908161cd452e4099819e016c30d818b0fc615ca02dc4df00b60d4c276831d0601016e0c5805b0a82102c30d846702b212e440f80990cf2119223fc44d08fd13be2f086030971137e30d84df0ae113b60ac909d07f2082481144df8202121226cc4230c81081e39e8b6c8147081c05144c78fc60862067c0cf0fc619fa260c43d153111ee39e8b82875f1abc1d781970a460862239cb1b0bf1031e1b580c688cb427422dc6e70dc603ac1ca418186da06020d4c6dd0e26192432681a8850f0d1c288828706622742175c6c705d510fe2c6866117f107f63c0886483d307a46ef41e5887e07940f381fd1a4d079677981e51ad910fe79d8d4503d23b9a21bcbd71abd0e862e0803e856713bc27a83a0855f18bc324864d055d08861a68220811319340444149820e05241598154871f0e3c862428b863a0a9c5cf85f10eca16ec145441988c6116a159c2b30eed104e26e849885570aac23286350d4a06921cfc35f0fa50bae70d84188557194c32a82ae842b08543118635034a0bac35382aa842b194c32a8214866b1d6c81f425f8d4e06920b3c53302cd00164858655000a0cd40d2869f1fcd07163118635033103be1b285271c460712044c649055e0224314839f01dd0406324825f208e1b9c08043b79d863f5a1cfc19909810e7622f85868713117c23d43838a6239d21b1c35f0589088e1008222865316543f340318f2a00c215dc1990645044633e8110850f02ac3d0812a84a7144430980ab02561f244bc423f86c618dc2cf872c83bf408c19241bd82ae0d84286416580de048c11f8219098e062c0b283571fea150c19089730dba136407a84590a3e04c40ef82bb04ce1034181838b218e0ca414581bd0b19077e1b685fd09be141434e416595d61ce457741238246043c013414f9c321bbc293864906ca055c12f865103bd048e087806f14c21cf4546410f8432150c0c58123021e05940a741238a863fd4037812303660e72091c2190a863fd40c5806f02460e7211fc4f10c3908663a6805b80de275c1cf80dd00b601bc7fa8541071213fc2a5861b0196104c348852b04a61ffc3c18ba110161cfc23c8ba4827b04c40aa405b873e037409e847300b504f67fa806f01ba42740b4839f0a82152c2a184d313ae19342a0854b0ca24274324865906b21c7c06586e30332002c09e80ef050e38ec7218e370b3e169c72083831c420edc064823f1b061f7c10c88450ab1104e5d4873f174d0e7e06e806f0c360e76545873515190dfe187815486532c9439c8b208577162c5b2415582aa094a159c4dd0ebd097e3248436834f0c7436e897304be180c2f0414f8ca20aca091c3570642216409140cb86be2d3c18e909d0c061b9c0cc80cb0c021694276413d820e04245bb4015873a0e7c00a410186be032c39386290331033e30d857880df01bc08087e3019d04063a6806f031601bc30d814f0e7e10fc7fa806f019e04f408080c90a82152c2a184d30b2e069a0a7c06f0c363fd403780cf027a040406485410a96053c23441a788b2371a0a7c54309a603d42958503153e28bc32280ab0b261dfc3c18bff029d04062a0854b0a06190c295861b034e10fc39f854508d220a43b38781104e040455041a788d215042a58643213a056454f8ab308be161c1bf8a58819f01bc09e861b08cd01be09e80dd0aca01ec7fa8e19032e168c06789fd2186149c0cb8e190c4a069c2098ac5080601bc02886fb15c60c8419441a78e7e27fa067cff501ea140c29383890a52147c2a288271f0638640cb85a3026217f41b6817b0b021cfc86180f50a4e0e242948545104e3e0c0bd80cf1c32065c15d85ff034e1bec2098ac515c60c840288329a2620c0c08e838b065117fe2ed817a8b03033c70c81970b46291415d90c28acb04f406e807b0aca160439c8a008b0327f42b2c5031fea150c2978565087e1ce407a81310a8a17f4413836d1f0616042ff835702ae25cc36e832108b2292412f826709720c0c1c590c7037a163450d45ff8e721cfc55b458182f6033c15d8a488acb150c3ec8ff50aca03d4098835702ae140c2a185fd06da119c4b986dd06421164522825f04ce) (ReplayFast.packedGroup 6 0x902066c0cd1cc5035e3f981b1057a092c30982c0805f113c3404001800200bc19f8339001a181c06b41e1883e0b320d7ce7b03c2345a01ec3c30079008e01181ae807b008c01e42eb80460e5a167c02311510b3601184428583008c55642bd80462a1a14cc02308910a260118a9c84df008c4fd42578046295a125c0231459091e01189de8483008c50a423b80462a4a116c023155d086e0118a78840f081c74c41e783e6079c73f42199dea3b2c0ec8f3c80ef111c1d383dc80d301dc03483e0840f3cd40ee8ee284071cec58b4187830e43440ce413382663e5a0e6c205157a3e6a0ddc313029106de4129038834716741c9417f868a1b3c3b741658b4217c209dc43702763da41e18f5282770f1c5e240ad804602b403d411d823a2cbc34b8b0c823b1a5434c8b10821f19bc12340ad815a2ac2082c02309050256101809481bb1bdc7ba40c5818a1cdc35640c5966a1d0458c40b780462ac2056c0230e762ab204cc023148501ee0118a6880df08141ad8769036e090202dc0d513b101661b6831301fe2c72013d0b110c9008e02c80b7004e1d14056807b00de008c572809900b5009e02c80c5016e01ec037802315c2009c02d40c5815a01bc2b740b7815a01bc2b840ad80f6008c08780b70e8603144f680ad13fd031605b873d021e01ec011805915cd02de037810f00f6008c02c8ae080f705dc037807a8063054c018406f80b2037405b802314b227b4062873f00b6296c002806e81bb008c06e80b714b21cfc52d8adf14a61b6c07a832f14a1037605b80c58046296439c8a5c816f016411680b680df008c0378a4e816f03741ab810f0046150c28e8a5d13da03140378505149e04147c188270a8a151c05b81cc81bb0374087c0230ca2016a082c0230ca2081c0dd87e714a10316011831e816f17b4226826f099a0b041ee806d016e3fdc06284f6810f119452440278806001410c4023810e008c01340878046021c23b4023820a186c01141058046037408781050e721b6c07a813b0a4e065c70c82cf158a1b6402886db15c60c8417f823b06060ab408e838b074904ee2958a0114360c3c0988165094e030407f85850f2e0db4524410f820a1ce401186db01ea021c158854301ba043c2018a99049628045198a1b02ca0cbc0d6852515460c843dc86dd034613cc38a82eb099a219a087c023020a1ce40438299140228cc52482791531041601186db01ea14ac04389fd020a285c06e806f02620c3c54484a7018203fc2c2879706da2912082c105010e28bc01182b1021e0d5c2018ab5142e05940d6830f0a4a1b6c19087b90dba25cc13384f308e609ec18182eb0716431c74e87990e42167c74f410f810e27845e389fd00461b6c07a813106fe285a082c087145e291410089fd06da0d1c01186db01ea150c08280af0f1a1d9c0878adf032e2a7c3498674821f1b6c07a89fd06da02bc3c887b70f1a054c55a87190e920c8436e86b504e6095a082c087148a27f401186db01ea2f1c42d89e08047021c01185430276188403d80238046043c21484c68047043c0bf80dd020a081432a8022820b043c043817f01ba2bf470c8543011e116428f81970c860d6415890bf1d8617140828091057a137c144821a857b15a41bd85aa843701bc591417f821e021c22a865d08d205fc1b880f5010e0af45598a97065e01bc10d8aa0857b021c39f806f02620c4c54482ab153e140423c810d059905fe1b880f5010e0a240bf8a468513065c70c85a3010e150c39f8a95148a04c418987e706da2c743c780ff0ef63e8c08e814b082620cc3d68309081e01f41f08a7a84b70e7454f421b85562a2a0bfcab3146209e454b410f88ce021e043861b02fd021e0bf8087021e2f24263410f82fe192484e86c9010e062c2a1868904b6192c3218ff505260c0429583070ffe05240878433025218cc340853d08420f2417985a10bd2086a12dc17f0ca21794043818b0d122f1c5f0877f0f6a0a24083820106920c3c13a81ad06fe096c15e417f810e08b4328817e84370a2441784d7097d05fe21d85cd010e3fd407a851d0bca105c1b6817f0f1a1e3c3c087af0ef6043c5f0868906ae1494144830f123603fc0ba84a7014a192c1a3821a88771934043854306421b74324848b0d6a0de40e68164882f179c2f241a9864225cc33b81a8839b193436d87b906421b744b986790ce619dc38b84170bba13440e68b5707c1021e013808709090e0e51b843d13dd08be1a887190262054422f81090da62f9c3bf8f83101e0e0c117817a8133016421d8005013110ee23d8b6e82d305a484e44178dae03ac27444138a5610ec1cd84130bf90a2e1a9828a834f0d4c0d343898a160e22182c5350e5d008e1b0802282232be408841b38d6206ca0b3c62b08fd02e62978166814702e4051406f87ea01ba16dc4890015008e0ab8022856706b41408e8a843706b410d424b89822ad2117c17908461262115c2670e11048e16d824a80eb0a0c1408a0880b308ac09182b3056201d42a1863f00b20594117821880b318fc1468059032908ae159807a824708ac091425f83a20c12091c2b30a86066c091825f02ca097c59d821884bf150c15981950336119c158825f00e90f560d2826309210b661c582d884bf0d4c7f581970c6a097a1d7c3d50bed0ace30d82b2873f0ef47b141378da2)))) (q (q (q (ReplayFast.packedGroup 6 0x29453e82e3059a1eec35480b30746089c11a84f9000e121c2a988dd14e102ce0af89d5042e024c052821b0a72047c0d2892701da0e542a980b310d1085e10d8061042e27c453f8ff514e60cbc53e82af0ca20c2639980b0855f1dfc7c187e7042e2d84059817a842f063c10d40dd8aea03720afc15f0322086a0afca5f024b0c24092832f02be29f2092cff514f6049410d832f084a0abc26a4125824a27540588217029e29fa10bc32f063d04961978a7d024a057e39b8a7e824b0c4451c8369043602c4538815f065e29f41b785191a26288c10b8277024a181c186872b06be2932197c6b104350cb618b817e863f1cdc53e4319824a0cb411043118ca202c4184c21b0e821ac453e402f8c6600ba06ec3090dda0372184cf730de23de206bc9e71422281c06b8a0885c3299443a8a4a842f275452f8a2314e2085c51c42cb8312064a0cece1917da44940ce42478e7602c2115c3eb060907d6042808d00da0f720cac28d06aa42dc44a4009869200220a6c2cb0009032e065819482531d0405840cb833a1e94116824701960c1c0948351213a1b2418e82570d2e090408387610f061dec3e28757029a0b0c0fa86fe8253032c18e80b70f4a091c12b822d0a82152c144839d0c85032e3d2822d048e04a405b835906fa001412680cb04ae0c4c115865907ae15042bd856b0bf6152c3628bec845709cc05b80b117920a4c15e82410456092a065c129019602da094c1590f4a08b412387330162194418086490612090418c84b905c2105407f842102521f02184c7a5045a091c39980b10602092c12b8697020e21943c187c506220902170c353054e0c743dd83c8859b0d4c296421d8542087202ec59100b908762898781043a024c30380a507290b2e13c823a859301cc839428794b20b2c5e0869b176d08ae0d68286814302841a0421d90c21ebc1a787230d0a0872013c0270fcd08565c682150456355a08ec11d05922cda165c6970d322ee2164c71f023a2cb434d8b0e858309ac1d8429987fa37a42ef829881b7296408380da855302ac6e642978ada002c02a84b31c6909b67938f2f077234fa12dc3610f4d061e1b4818684070c5418c8b92818b03141018b36847f18e482141e983d233ec6fb81db1bd907a60f48ced03ba33aa0f4c1f503d105ce0b98b1484570eec6b3421f81222f3c57a8d20842b0f1c1cf41e1877a0782106c5570d62449a104c2a705cd071e77481dd043105ae28c823e804b05ac1df86f5004906867958f3307fa36da0c3c36b15ad05ce59a8737166505ae1df816b07860ed46ac416b9a9e0ef47a240bd867e02f20aac31316390526102820907f20c8a06dca59021a2b42058c0b113fa036c30d8ab281b705ac55a80b113fa0b043f189e106c62964321825b058202c44fe853b02d62ad42a58a6b01b60d8c52c830b031a278439886c90a320b243aa8ff501ea0524094842104da2a540b481550556112c13e863b14f50556160816b156a3fd407a80db016227f40c689e10a761cc4364854b14d60d8c52c830b029204a454a85310842054428c82c9145e056454480c90a12144432280ab07d6061c3c48bff08ba139a06dc2c102d62ad428c80b113fa14ec0ac84c9097a03d40c78155025206340c489e10aa6054435d8a590e620b240838297145e05cc54480c90a12144432280ab030e036c3c48beb1afe11746c0849309ce0fdc6be4173855607143de903d0729055616084cb156602c44fe816b156a12f40c78a6b062e03d429d818d13c21cc41b186c914b205260a484db02a905ae16081c702e602c40b589fc81630b040d08ab5016229ac39b81c78d622aca058cff501ea04c429980b10582064419189e10d921ac40dd8ab2834305dc0d0819306ca0b1416041a180c20b02058cff501ea04c40d08ab314b20b04058831d06c629ac39b8ab4835714643c541a18d620b02058c2c10d622acc1b18ab5016205ce39b8a6a81630b043588177064605cc40f8ff505f60e2c0588a4504c6285c14590c70fae12e2058c2c11fea03d42998363156a06444f0851306a20c8c37186c90a720d4c153836d167a2f9c058878d01fe13943c0886105c61eec0498693023e02943918a95060a10cc1ff8395151105ce0b589fd02e629141b68ff5054e0c7440f82fd01ea09cc0e380af0f221edc1e6825882e7207c1bd82670ea505ae0c782c0826f37cc7c68420824704240b540d7861604344c2400581320dec0d5824101ae05cc0028319036208b41a982a7026e0b82002c2410246095c14882c1051a092c00280b70e6608b406b837b035606b474e86dd08e500161bd81ab051a092c120812304ae06b414882c1000a08b457e8afa800b001420182bd0d46091a091c12306f606ac1a981a08247087c14882c10246079639980b682470dec1a9824105220b042e886eb01ae05cc14686bb03ca048c165820d04561acc10a8afd09a63cd2115c805032907961258727032e1ea412382bd01920e3c0558db481af0a3412582910582181c06b8611016e0d647f541ab86f60a340d587731ae21b2c70d82910482079412582c101ae184405b8359055106ae0d580b705220b04399821f845608b20f2c26703c906ae13981ab06a60b3414882c1051a092c7f58e19057a087c1234303819202ac6e742cd8c0e09040b985a506a60f520d8c257061e) (ReplayFast.packedGroup 6 0x66e1fe84011ac5048e040808d024633841fd8cde824702340408ce680b70a4c148805b0336048c5028a3d143a19e411181f51475088e00282910cf20604191805b0445066e02d800505260a440c880610646286c0c086790336088e212808d0445066e5198a9913ca032454681b3015637240cd8ab70db605ec07a80cb1b7d048e33b81228443064400241f58366185c0fa4123800a08841498273031e048c50187b313cd048e02d8005011a0a440c780e706f6192433c8673064608841498273044a048c04080d50e161c742d38214844b1094111c1b50049088602d800505260a445078191030219cc10e8a9703363fd4110842504821352110c9d9144e2a042f58302843b1ac400241f5811a02043398d6283df063c0024123800a27cc4f481b307d6080409181911391048e30b850f044a0b1c10b405b800a14e402d40df83ea03ca02dc00500c20a44002818f01ce0dec0c8805b00c60a4c13980df09861b6c0f78123043a27a45188a27140603543d5421d85220a4c09180c904e6080410e82730ce61ecc4f989c90c2e0aa2091ca3f139e291c51d8123143908764ec8a81153217ac11040df800a114407a80df0bda133c16e871681bf07bc06f8a291506276c1d68a3e81bf037c11741ef81922adc5468a3313ca286c0a180ab0a7d037e22f80df13b227244eb81310061037e08480df0efe1e0c7c1880b167a0e244ff405b800a018c2288293052209cc5e4818f01a2130c267819106f20dec07a822f00b627fc50089c913ee1a54387405b967a1e343c0805b14662a8c0f789e480b72cf43c78fa30f261e34098836d0a66054c38c8223043a27344ed8f9104021b2402d8254843b1c643c0836d02a6219406f8a531452080410e8332845f28fc4e789eb147a29242858533045d090e1c58bd10709090629c844f06ee018c046857f004908ee85c865f1f5508b60c889cc844f130c1ba4225869a395a111c351069e2732063c343018d086e29c8004842f02ac30b84088133023404c42158d0e0e820afc005058a3fd407a815f08de0d941af82e113a50836162800482bf1a4c34c86951496057c53741d79dd63c340eb8ea681070ecc04141e5876617520e1c3b30bb107061d9884c80bb0f1402e41b3886a01720d8c3c300b906b61e0805c83570ef402e41a9877201720d3c3b500b9068e1e3805c8337174c02e41978b9e01720c5c1510445060633b820c818b196406240318a6a00c20bec3c1053105ee36d8c64807b00d401e4137879604da0bac66f034505962df816481f712bc07d415f835600120a7c3630009053618a83171645051e3068be301e5050e0438a00828310bc271842a8217112c00240ef8b8e13f2066c10b01de033209dc30b062e296a056c05d08820c9404680ac824b176c4ff410b920e0332082c5c90b7e0092081c0ad00b903ce09d83e700b903be0a081431a0503b61ff85f281970e6c02e40b9941a090a05bc10702122cfa056c26d1d6a34ec1de8f248103020402e409987ca085402e4095834236c41fd8db2804b0f84012805c80f72f3402e4029871a0172002c029000a0254116807b0132029608081288133001408280958052032c00286fb036602b2002c6430196062c1378029063a0d740ab902303fe025405b8975047609cc2548004812b025411680cb031609bc04c8289091e00a418e82a706ba055c38f80a5100e0e2407f8d7b169a15d47e781c105b23e2c25d40a58a161c6422f81310a66054c7c1880f0f9e05ec24c84230475026601480cb02ae0d74811831d04490256065802906ba055c81181b3034d015e24f84e1093900a6014819b0052015c30d810480af1f8c065402981960d5c02b80b1036200a4116818b04de095c1678ff5029e03d405c80b7047604c41a5869701da194404c836d0302035458e878d0f2203fc0868103021621843ac84a705120af4290850f00620fac0ba872308c2029430a860b012a005421840ed80ae02c40658241031609bc7fa80f50262092c11d80cb031609bc328809906da060406a82750669015e014822d01960d5c12b81570cb2015c39980b70a4e243470c8ff51d5a168c76184d30d8a195c3458fd1037a098c12580ef0566090202bc029045a079411d8057057a10e4065818b04de38640cb8ff50b461a9407a81310fba069404c4057847600a411680cb031609bc39980b7011e0aac1258279013100a60658357005203b44b940298196062c13782570512043401480b100ae03cc1398005036208ec3f384a907021e341938331057a1f0c04782bf0d3602da079c0cb06ae25ca02bc02901960d5c12589730162032c0c5814d04dd00a612b80cb021a062c137835702fa125c4b9824b016e001412081b1069e1a6c285836d035a0b0c02b87c701ea1df4014899300b903b606583570352032c0c5826f000a0db41268273064202c411d80e701aa1f9c13c853507021b6c3c8824b057a03d42ab87b701e6129c0988259048206c40e180ff028e076c6f1405d824a017452f40b388b60c8a02ec21b031e086c030805c8127041c0aa405d842e057c4ea805d10ca29fa02eca4d043601844f8805d02be275410b809301be29d2049c21702be27545ce86d303de0c9c5a484a116c6207c13984a91735017635d8a7f0436207c18e82a70a2a0d4c10b815f13aa1d84049805d01fe)) (q (ReplayFast.packedGroup 6 0x6b204fc15d0c5a24b200bc017006a027c460401791fe07dc00b409f83b207c468e4097809209740fc40939da6076c6964089813e025c7d840759cb2199c72e406181de079c10c4059804e01d405840578aa60092016c005005a001402c8a6100c22a3402b8259149d016602b8a4f000a1ac4545814f03e9015e0448a6100b2001402b89d70a9a07d2044c0050322275c02bc05900ae27cc1a480930c85021e030800480b308745454057800a063c530805900ae02c202cc005031a275c3288a3b0d62063c5458a6100b20da4541832d04462bda02cc00501122a340c78a61000a1ac439b8a8a80af00143a0802d8d622a2a004c00914c20c4c34b821b000a194451b802d13a606344f7813106da2cf40aa878f021a1dec5328a090296018c040402d8a1e1c6410d800502a2041c53183eb0a62066c53280630366032c21381fd0ff9002634b82b10dd6123c10d8005089e00243288a37005a274c0c982e102d2018c056402d800a0634253805913dd002600286970562194451b800914ca0b84285847913a6201c0c68f830059002610d8005089e1944189869705621c7c031805702b206344e98367020e002405982a101a5015e0028651146e27bc0988b3d14c61e3c06583231f461b2402b402d967a27ba013c6431462009c5108005005a02c40308733146500b65188027144200b450f805b103d009e51880270e6e28ca013c027143e02945184027810e28cc002854d004d00b6002822d06920014049818f13d1009e4e68a310e6e0e745198a29011204a2006c651000a0034016819101521b6c088802681530014006802d0322089c07a813114c62f4c3c7877b014e052c0408a0e814f0c5c3588a96805b029c1b5802d015e190a016c0a7001a0014227822708661e443ac80a914760fac05580f50db6044401640ab8a6a032c21340a9814e00340bb800501ce113c11380d5015202ac2bf80f50196154c70440ab8db604440fa8a8a815310cc11540a7800a00340c8844f086628dc1158a60801b05dc0068192810f1cdc518402d948e1cdc524402794c62a5c00ac73715310036006800506461b24030844f02ee10cc7fa80f5045e0db40b78a8304562a3a006c05b103e10cc002844f057a1454338805b00c214e40a9800d010e0aa438c8513002a14d41f5822b025628d450e835506020384183886501721dfc35b80bc802b144c28a805b0a72294451e836d0316289c1aa830101c20c1c016400d8866001422782bd0a2a19c402d80610a7200341aa830101c20c1c00a8511004e294451e802d90b602e411280f4804f144429a83eb045610b451a8a770ff900565408a4f1476009c546400d8866001422782bd0a2a1924326805b0646018429c802d04a20d240558a811476224c5468a250fce0c141b682010e32144c20580a701521e441f483ed042e00343ac841903d60a94151814101ea162400a40ab8c0a02ac1158a26857b275c4e7822b13b10aa654080d51475071e0658f6281df071c74f40a1814203ba14cc2990551070683b81c085731ac42fb42af855e3c22159cf4b1abe06a47ad42a985523d3a155c0b105562ada157cd3103523c3a155c74114dd0aa67af81a91ac50a6614c81a70356354214ccf470362356a149c2c9004908261048324835b0a6414981b1035a350a14ccf271a7e017479842939a76068c79441bb8e6e2b6a049c1310a66024c08383130c8e06ec19587790dda2b22063c317018d0a46317839481db03b47b08d6503523d42144cf6d036235b213cc1ad00ba358a13acd6904df3d5402e8f708143028427e41a19ad23d540d48f6482e706c47aa40ed81da3d240d58d5281db06c40b94095834203b404a426d95a6041c084cb8102122b1a05bc0b713990966399881f00b602c206ecfc301ba3ef210bc153065104ae288812b0f92085a0ccc653018208fc0cc40f7840a3e2c07b42559bba376c0d48ce884830f441e78798844f1144002422588c602f201ec6650079082e10282d682db05b406641c38182064a0bec53b0b6505ce6ae81a71ac903c632482ba818b03140b9408384160814061405386ee001201dc18d000900d674580238496089474680910cce09546878227000a130c04882251d1a00ec6f0805300463a1c742858f006a43dc6878227044a3a34737876d0b62020c1d481c28077089412a803b024e1db2038c005098643da01dc2551a1e089c00284c301220894746803b1cde03c46c482591d0e12ac0388e851c9600d412083f5057103c604882251d1a05f4742403b8122089474685b1007636240788e848077095468782251d1a16c4113800509860244742858f006a070c15c883707ea03a4120803b1c96093441a425984aa08941cc802484ab0894746822707a23a1c2d780050986000c74280911baa36246f487db01d2049c737806520ce09340e740718b6201c47374227844e08947468d0f00ba3a12113c2251d1a361404881ad1d090896112904b1a1d0896002822704aa089474381ab1d0a001426788570b3a3a3c330803c84ab0954742425782da2092120d02f0481095632c803d0cde3a3a112c24b044a0242125c553000908961e784eb0449090609f8e16844f154c04842259a1e06c47424223800a1d040588d1303eb1cdc546419f88a2089a0cdc531033d048e040808d0246066c6a583ff1aa1) (ReplayFast.packedGroup 6 0xb4220818d016a00c44f7831713fd00c622f81310a663e4440b879517a629bc51b803114c502d6550831714c90046004821b0022043484e81590ca2018c05c40118012043c10d8063213a03ec08686490182004405a40c182b2086c1f98118816b089c08680cd02d2431c1f04009844e1a0402d865100120a5200dc4b31c01002606982270d020434066805b0c9a086c0318233046e03940b880090036393c03940098166030405a855d022603d410d80630ca208740ea87d1080a1e6423580fd096e0022072c2270d02016c0c982270d0208a411b823302261934324821b00c608740ac909d2106408c347856d0b5200fa069c0d3044e1a04328805b052a01cc1c882ee81a7089c340810d019a03d402d82730436018c328821d064a0a540c680f100e60bcc17a8151037208f436481ff067e18c405c812310a2393c08c40b9819a086c0c480b901ca393c069412381ce048c0f481e71412061c0a681bb15b905360b784a91609048e09281430e6e0e0a050ce4f0141046e05c80a0821b3fd4113864d088d04260c88142806f16b42eb900f006d036e0ac8157036d02de06d81090c2202da084c109056204341364119817213f2082c29b04fa0172081c0f7019a02f2071c48d023901e600e84d480730c24500401d81aa023412581f500f202a42a5801d00f2038c06a80ef0496040c01c8072820717dc02d808d0b3a167c00387e917c6040c07686f90e422e141878b36803b01e407180d50bee016c0f780ef049602340828119125616742cf80f5000e2f8c07687210ca201cc0a180e705e60bd400e825502622b7208cc0e301aa1e72082c0d5168601ca03cc0e301aa07f403c85a10f3901e606a80e300f20c94082819306ba046415381fd0bee0b9c35e80f0820b07f407780d517c6038c03c83250d7603540fe85f7049602340828651213a03c433b8b430b3a167c00380ed0e42046c0d08b5114dd046e00f8a1a820b01e4179909c80f307f412580d5011a038c07781eb00f20414081905b0bea1104076892b0b3a046c3f782a70df2001c08c871b0e42026c5cb8b37072a048c0a641eb81c603540fe85f7049602340f5810308820a9c1008fcf0072194433b871b109e0aba100c0e301aa023412581eb0206110415381fd0bee3f3c01c86510cee1c6c42781a083d703540f541fd81aa092c04681f5804a07ae0778c648013286400487371435079e5958b130e6e2ca20d1cb5516a61cdc5a041a18342069c0d88d2e834334b40d58f0682e715b41438d0481a713f40878508800f001c14c800704960682014c029151d001e06982750496034c00382790511034e7fa8be2800f068c6a88f571ca6399c0f381a31eae2f8c0038173018a17dc0698f5482e7068c7ab8fc317c6001c6a88f4f072a05cc0778256800f068c6a88f5717c63f0c00c8e0f1e9e05cc410800683cf04fc71c4007800e02e425141a39aa2068c2e5826f04963d3a0ecce371a9a04fc73241cd9c52199c716400994da29bc0048a4a80bb017478d41b3836600b20e5c0cb1eb5032604680c38566030c6a681a71aad030e15981ab03623d0a04dc0c30192026c0b641bd81ee02f20d6c5df1025067e095819b81621cec15541998b463eb20c8c737141102262ba90e4800b022400240a7814e00120b5c16b0009063e15c8004831b3ea4002417d82fa00120c5c23b000903c607880048303067c00241759f5600120b6d0b90009057615d800482b7158c002402f805e00120aac3750009054e0c0800482a308fc0024149829200120a5c54d000905061b98004826b1074002411182220012031c063000904ce212800482571d54002411d97de001208bc2b70009034606880048227344c002408b81160012087d0430009041e7d8800481ef14dc00240ef897a0012071c4cb00090356264800481a7131400240cd89860012062c44f000902f62aa80048177154400240b98a9e0012059c51b000902be28b800480bb3c2c02e8d32815b00142fd82ba8153152400240a59a5e347404fc0650b6e073a03dc0050a2e16e43d68f7f0cad004e002836100f6004c5f48405055a06f2009c01300f707440194013802600cc202885306c20814057811705b5004e1b081570026044c07b40738646001202bc057000900ce002803306c20b12019c00504420d84102818d0a3600cc5f4825b016a0874192807b051e043c1388dd501c604cc0b6807300ad01ee002803304420874192836117d202d428d825b00f6141c2b3407b800a0d840198be902ae088428d821d064a110428682ad080a14e403d809f019a023410582330aaa0f64054409f800a055c1b0850d055a14e41028fd10442154c0b8846d09923194056407b800a0be4191404d87c601ea019c21d02ae08141b08fd10442084419280a5022e02ec0268045013e0924019863904f500ce2b6832502b611048628799023a3ba474f8f2d1a8e3cf42d88032814b00141108325014a0d8406080af04d202cc1918005018209fc0ab820506c23f4411085c1091a09141ca81990396154c0468c6500f502ce09a8566815f08145938f9a8157114c00240a5800a08840ab820506c23f440c690d9013e03dc002822108820c941b081cd015609140e58b0b014a132479a8f39049e3cda055c00504421104192823502ea029426480a9840e0312052c08d08ae))) (q (q (ReplayFast.packedGroup 6 0x33410e8005072a010c6ea90e702fa2154871806905be082c1388059041a0cec6c6801904623c5478b82d5049e3c6200cc0f500323c4c7908dfb083e19840d18bb3006e2e2a00cc66701610016046801100a600bc10e824d00d601c415880191baa019c0028015083643ac03780490462011c1af82d105be0fd42fc80590b1200d402e88130fb61f847d380e9108e20e403681dd1dbe389423a801a80db01b47894047805e023410e806b0032019c20d80491baa0014038801500de01fc04e81de803300bc10e806b00e2438c1538019010a011c2d181a48033014c0468011005e0f74066806b043a01dc138820506360c1c2fd90e300e203d4057806904be1704007812101d61084104805901fe16d405884b1003205e458e407780d600bc02485a5034901c6192809680d701fc046801100a600bc1ee801d043a01ac873817509e6049c0388325088201dc19b812f00a218ac31c863500b212cc7824077815e014c035821d064a439c0ba84f30fa2064c0c482fb05820bda038c06b21d6106c03882e508e2168c097407190aa045417882ca80db027c76d405d80ee075a017c02f00a7042c046402f834a02342ce84e907b6056a00ac0051f0900460368015005e014c008810b020e400c279807d02b61724085821d07a20904038832521ae017203ec06d002a043c01780530022042c2468089012a0f44120807100f9025604081068113042c057810321ed01de0ee8ed280a716f4083810f07de11f4862402f801201b200ac06d001201b40858011002a00bc0298077053e022406690f700b90226036810b005e01dc079407d853e017203bc10b07a2010c06f40538afa01b401780090022014c08580cd21ee1e64038c37b00b9014e017807080970a04013403f815e00fc26c85f0805f01b42de810b015e00bc01f8f7f0c3e05042f8402f879e042c2ce811c802b01b408580150b7a0f3c07140158afa0044036810b01e6033487b80090f321fb410e805d06f608a411b81de8023170c036810b01120254025803f0b4a043c0b681c909f6014c10e83d1019a3ed4830802f21ee0044067889103bd00462d2810f021601a410e8b3905a62f44110800900b20a7c0588015002200c2017c06d021602540258089007e169408781c902da0fc427d802f041e408c59c402f8216022403e802f0cad014e03b8052811302bc0444095821602bc2de85a1007e02261f78f7f0cbe05d2040c4f302b5012e0fd804b00e301c4036404b809601b41e880cd21ee07e403e807580120a7a025c06d021601d41e880cd21ee07e403e818b09e6088402585a5023d012e085804b021d01f611a8233021d01d60fd8071821603ca025c04b013501b67fa8c6480c7210c0da81bc80bb02c410f876d070e19ac0d74053a1ce03ca022c117096620fa01dc3df018500c6418866d0cd23582014c5bd0436002472982e90311006603a866d0cd239a200ac0150cc619a473540159cbe196c72e400f8b460852005c029002a006401886eb001a19440058073010e06d40f78007811a039c0078025028602243d680ed0e42001a00aca63007601140048019001a064c84e8649036a00543608113052208542cf8bfb0049005600a8030808b011401d8031022619444ec8a63005a289c2f78a3c80770114089803b006219440888a3d14c627d451380f504ee031a022c031002a298a01bc737018e2bca014c01d00330024018801901ee03440068053017a02cc0aa80c9006e03cc7e18e53104a0764014802c806f1bac036860901b900c610e8a96803300340a380c8801f003c00c8e050352381a00cc1ab0362380a007ccf719ea069c679400d818a089c707824b044e003c03e804d0afe092c007807d009a003405d8018801f003401d8679001e0114125804d044e0314707400f84c2003409b800e803342740068159003212b2007c22704960174835800d02ee031432c8d231ace35345cc85b10b1e003c01881830b06342c6b586f1006d00c609c800c801f41ac69186a1075633e4007884919c500660628227025a0064410400d801a27d41138ff5049603d463280cb011a00c46ab4045844e0232018c08113cd00860b5859b0e8d006e37b866707a615840f24011827e0732004c21d0016004419280110012194411386730cde006c04b8ff521ee2cc4012401b80421944008821d0016086c031801b0302035c07a401b81ce11042b6801b02120492010c0090cde19cc84e803b02b20044005821b00c6089c01084b501f60be407881670c5218b41b3811b07b90086004821b044e062433786511fea419c14940118012086c0318651043a089c00880cd00624274339810102d219bc0cc80f102ce1694012802105ca0bd483381888043192401d8045092a03e401080c080630024018862b01e100c6008803101660d740ab80cd0436018c3288071043601cc1538163014101c6004862d01e10046113800900220cf4326866f088d00c60058192802304cc113812b001212043378ff5088d002e02d881f0442086c03180550436018c110800b0ca207bc004821d00e6021c0cc866f00b60dbc11386590966039c7238e2f1bae38fc1758e3d050a39140388e26801300242f480f08013002408780d30022089c0048095005900460088009044e1a0408680cd01ea016c10d80630ca20874039810f0d92) (ReplayFast.packedGroup 5 0x64001801107ea16ec01f90c50ad6007c0f7822107f200848648195008a090c1798145009e005c33080b702e5008610e85f70216006400180730b76054c862837b04ce10fc058401f843a0eba00cc0190b4208743ce8005801a001200cc5a1043a215a007c10b0022000c012800f003e006403d401f89f603640b640198216003c0018001064a0a9c7c48011004a00641ca849b003e093401d83f500b2008c04988130fb603a405280b103b6198476e40198006042c00890b70049003e000802f06490006000829d053e006400180110156042c01d8025001e3e2c019844100420a5a00cc10b0006004413281d303a2028c246810f017e00ec007840700550006000810b000600441fa8025002f005c09390b702ca013c00c81ed03ee024401e8e92803300d43cd81f11dfa3bec77c81ad03c1000600180110156042c05780190882080c1ef80cd006e00042ab88570061000603980190882042c0578003002202ac1ef80cd006e005c093826b054e0744000834106ba0bec2108192806f0a9c14e829f04ce098c1ad82ff05fa048481180db169900be14e829f056a3e2a00cc0030022042c1fa8d3d1a7e00646958017024e33c420f805f05d6350c85b81651a8a34ec68886650082058200bc1f90abe005a00cc29d04d2099c126801919e2347c20f85b70382073a00cc06500be347c1328cf0802b1ccc155400380060024046400380a602bc09a80030152014c0578557023e3dfc0ae4013843a01e2002c21d0bc617a401f4003800602340298005002607bc0be83950ca20a7c0a880ac802709a400140058006099c0098003051a016c0298019011a003c1ed801d043a001400a839502ea1b341f7808704c60de43f5902309660182009c0030026194401b40138006023400c8053072a064c03a800300a6003c10282392046004a00cc003011a014c0178019008602040ba4043830a047201bc1c3053d0066001808d051a020400c402f8022014c176401b8436056a002c00306f6001200cc107002b08843f2400f89f606fc0b6400580060e4410e8325054e3e243fb4003811a001400181ef0029000e046800505be0874001800f040a0d5416b90e70821003e02580b0800702340088053005e0f7400282df003a000c40f8af1044201547164003802200bc029808d07ba03340028019001e0d6408b808f06fa084c0288221000608c42da805d0fca07743338ed503c6366a007c05300220014017808d07ba087400e80cd003217ec1108073034a003c2d2881f000607740f9801b05e60a5a00dc2311dbe199c143401980a60e5402190e705ae08840414005811a0044029802f07ba)) (q (ReplayFast.packedGroup 4 0x3194006807300120132001c007001e156c0c78002801f02347c680070db600342fb804c8017001c000836f011e003c00c801b0db6003c001800f0015006e003800106de023c0cd401982f6066a008c007048d003e10d815b001b001c000821d001a0044007814f011e42743f180190162009c141813b0e82278c52d817f065625040e286930339006600380b10e822a82008c00d000e0354077821d02d217dc001400f800e000410e836f033500360038001043a0dbc002c011033500067fa821b000e03d40008005016208745368a6302b6001c0cb85f718ca071a002c00700020874536800d000e03542fb8c650005000600380b1010e01cc3718001000a087403986e3001d004e0038308801f000450c400d94ca057c00a400b800e063a004c445000f19440038009011a003c004800d01e600a40644007800e3f4c006821b0012003c05e4007801a086c004808700e6002c057821d01a2018c00e800680170024005800d03663fd407a857f0026072a00bc61305060c6200ac6eb002a02c2008c14b032500163998a1a8007000c046804c8007092c00980988003000400d800100060044026818f02660006001801100ae0004002800f9fea004a000c21d0bee005c000800f05e601ca00bc21d051601cc10e801d076e045c2fb80cd0216) (q (ReplayFast.packedGroup 3 0xc039822100020874005800906aa0a340a4840d01c240ea006c221010e004c3218001005a279452e8a010a220c4c09e400583de000e003821d000629b400a814b0006298c00189d3000e000c000802d0162094c0458a208007000c00291068017001c000802d016227fc1c08a46800b052c0024003800e0014000802d01621f8c0458003014e276400b8a268007000c10e8009800e000401680b113c6094c01340058022000c10e8ab68007001c0944001800e00041b7800d0006042c0a0819e8007001c04680090db600342fb804d000e023400580090db6003400185f700020dbc082865505d210840024009811a) (ReplayFast.packedGroup 2 0x380050002000c04380b10e662a62002c21d152e00060018221043a00140068001001612840044001800e000c0068221010e0874000802d0162003c1c0801313ca292412984a1004d003e0038003000a021c01c400d800a000c0068007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30537 : (runProg 6 (evenMask 217) (s30537,get4 s30537 0) p30537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h64 h72 h76 h80 h84 h91 h98 h103 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z4782 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6078,Z1943,Z1943⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7125,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z3994 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1214,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1214,Z1214⟩,⟨Z2174,Z6426,Z2174,Z2174⟩,⟨(R Z2892 u128 128),Z7499,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4284 u84 84) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5323 u84 84),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u45 Z2330 45),Z6756,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z7637,Z3080,Z3080⟩⟩,⟨⟨Z750,Z4606,Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6909,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R (R Z4802 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1986,Z6150,Z1986,Z1986⟩,⟨Z2764,(R Z7208 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4023 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4886 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2215,(R Z6506 u44 44),Z2215,Z2215⟩,⟨Z2975,(R Z7522 u98 98),Z2975,Z2975⟩⟩,⟨⟨(R Z508 u76 76),Z4350,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u91 Z1446 91),(R Z5386 u84 84),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u109 Z2362 109),Z6810,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),Z7673,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4662,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1787,(R Z5793 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2552 113),Z6965,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,(R (R Z4820 u8 8) u72 72),Z1142,Z1142⟩,⟨Z2051,Z6242,Z2051,Z2051⟩,⟨Z2783,(R Z7272 u44 44),Z2783,Z2783⟩⟩,⟨⟨Z293,(R (R Z4044 u8 8) u72 72),Z293,Z293⟩,⟨Z1332,Z5093,Z1332,Z1332⟩,⟨Z2271,(R Z6602 u44 44),Z2271,Z2271⟩,⟨Z2994,Z7543,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z568 12),Z4416,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5456 u103 103),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6832 u44 44),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨(R u64 Z3282 64),(R Z7733 u98 98),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4716,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,Z5869,Z1830,Z1830⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7002 u44 44),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1177,(R (R Z4850 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u45 Z2095 45),Z6366,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2854 64),Z7345,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z347 u72 72),Z4203,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z5236,Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z6723,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3037 127),Z7580,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z688,Z4538,Z688,Z688⟩,⟨(R u93 Z1534 93),Z5545,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,Z7773,Z3351,Z3351⟩⟩,⟨⟨Z995,(R (R Z4764 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1867 u98 98),Z6010,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2659,Z7083,Z2659,Z2659⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6094,Z1948,Z1948⟩,⟨Z2737,(R Z7138 u44 44),Z2737,Z2737⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4006 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1225 u8 8),(R (R Z4872 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2186 u98 98),Z6450,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2927 113),Z7504,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4306 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1424,(R Z5341 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z6771,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3088,(R Z7644 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R Z776 u95 95),Z4614,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6947,Z2522,Z2522⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z4806 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1999,Z6182,Z1999,Z1999⟩,⟨Z2771,Z7230,Z2771,Z2771⟩⟩,⟨⟨Z264,(R (R Z4029 u8 8) u72 72),Z264,Z264⟩,⟨(R u93 Z1286 93),(R (R Z4891 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z6538 u98 98),Z2224,Z2224⟩,⟨Z2982,(R Z7526 u98 98),Z2982,Z2982⟩⟩,⟨⟨Z512,Z4359,Z512,Z512⟩,⟨(R u29 Z1472 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z6815,Z2382,Z2382⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7691 u98 98),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),Z5804,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2574 u98 98),(R Z6975 u44 44),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R (R Z4824 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z2056 u8 8),Z6258,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7285,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4155,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,Z5148,Z1337,Z1337⟩,⟨Z2279,Z6622,Z2279,Z2279⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4442,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1506 29),Z5471,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2468 80),(R Z6839 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3317,(R Z7738 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z957 u27 27),(R (R Z4751 u8 8) u72 72),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1849,Z5958,Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u119 Z1184 119),(R (R Z4854 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u109 Z2121 109),Z6371,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2858 64),Z7371,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4223 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,(R Z5277 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6732,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 (R u91 Z3044 91) 127),Z7585,(R u127 (R u91 Z3044 91) 127),(R u127 (R u91 Z3044 91) 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4543,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5559 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6864 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7797 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z999,(R (R Z4769 u8 8) u72 72),Z999,Z999⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1095,Z1095⟩,⟨(R Z1971 u98 98),Z6118,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2749,Z7180,Z2749,Z2749⟩⟩,⟨⟨Z194,(R (R Z4012 u8 8) u72 72),Z194,Z194⟩,⟨Z1236,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨Z2206,(R Z6466 u44 44),Z2206,Z2206⟩,⟨(R Z2942 u125 125),Z7509,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z491,Z4318,Z491,Z491⟩,⟨Z1428,(R Z5350 u84 84),Z1428,Z1428⟩,⟨(R u45 Z2338 45),Z6795,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3098,(R Z7653 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u80 Z819 80),(R Z4627 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6951,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R Z4810 u8 8) u72 72),Z1132,Z1132⟩,⟨(R Z2003 u55 55),Z6198,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2775,Z7240,Z2775,Z2775⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4034 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R (R Z4896 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2232,(R Z6558 u98 98),Z2232,Z2232⟩,⟨Z2986,(R Z7532 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u12 Z519 12),Z4379,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),(R Z5405 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6821,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7706,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z906,Z4698,Z906,Z906⟩,⟨(R Z1817 u103 103),(R Z5823 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6982 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1160,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1160,Z1160⟩,⟨Z2073,Z6274,Z2073,Z2073⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7312,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z314,Z4167,Z314,Z314⟩,⟨Z1346,Z5174,Z1346,Z1346⟩,⟨(R Z2290 u76 76),Z6662,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3024 u27 27) u63 63),Z7567,(R (R Z3024 u27 27) u63 63),(R (R Z3024 u27 27) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5479,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),(R Z6843 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,(R Z7745 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4755 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨Z2646,Z7024,Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3982 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u95 95),(R (R Z4859 u8 8) u72 72),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2145,Z6390,Z2145,Z2145⟩,⟨(R u119 Z2869 119),Z7490,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u1 Z414 1),Z4235,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1394 91),(R Z5286 u103 103),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2318 109),Z6737,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3057 64),(R Z7612 u44 44),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4548,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u64 Z1624 64),Z5605,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6887,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R Z7818 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z1003,(R (R Z4774 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2676 u84 84),Z7092,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1114,Z1114⟩,⟨(R Z1975 u98 98),Z6134,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2758,Z7204,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4016 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2211 u44 44),Z6486,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2962,(R Z7515 u44 44),Z2962,Z2962⟩⟩,⟨⟨Z504,Z4336,Z504,Z504⟩,⟨(R u12 Z1433 12),(R Z5371 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2358 109),Z6801,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4642 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1765,Z5754,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6956,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R (R Z4816 u8 8) u72 72),Z1136,Z1136⟩,⟨Z2033,Z6214,Z2033,Z2033⟩,⟨Z2779,(R Z7252 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R Z4039 u8 8) u72 72),Z283,Z283⟩,⟨Z1323,(R Z5073 u84 84),Z1323,Z1323⟩,⟨Z2238,(R Z6575 u44 44),Z2238,Z2238⟩,⟨Z2990,Z7537,Z2990,Z2990⟩⟩,⟨⟨(R u91 Z557 91),Z4402,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1487 93),(R Z5423 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6826,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R u64 Z3278 64),(R Z7715 u44 44),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z927,Z4711,Z927,Z927⟩,⟨Z1822,Z5848,Z1822,Z1822⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6994 u44 44) u98 98),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1171 u55 55),(R (R Z4834 u8 8) u72 72),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6354,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2840,Z7335,Z2840,Z2840⟩⟩,⟨⟨(R Z322 u8 8),Z4183,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1350,(R Z5204 u84 84),Z1350,Z1350⟩,⟨(R Z2294 u76 76),Z6682,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 Z3030 127),(R Z7571 u44 44),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4526,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5504,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),Z6850,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,(R Z7761 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z991,(R (R (R Z4760 u8 8) u72 72) u103 103),Z991,Z991⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,⟨Z2651,Z7054,Z2651,Z2651⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1205,(R (R Z4863 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z2158 u44 44),(R Z6410 u98 98),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u119 Z2876 119),(R Z7494 u44 44),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1402 91),(R Z5317 u84 84),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2324 109),(R Z6741 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3065 64),(R Z7633 u98 98),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z741,Z4584,Z741,Z741⟩,⟨(R u80 Z1646 80),Z5621,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),Z6896,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3433,(R Z7830 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z1007,(R (R Z4778 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R Z2680 u84 84),Z7107,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1056 29),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1945,Z6081,Z1945,Z1945⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7128 u98 98),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3995 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1216,(R (R Z4869 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2175,Z6430,Z2175,Z2175⟩,⟨Z2893,Z7501,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z462 12),(R Z4298 u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5325 u84 84),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2331 45),(R Z6757 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3081,Z7638,Z3081,Z3081⟩⟩,⟨⟨(R u80 Z755 80),Z4607,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6910 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1120,(R (R Z4803 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1990,Z6158,Z1990,Z1990⟩,⟨Z2768,Z7209,Z2768,Z2768⟩⟩,⟨⟨Z244,(R (R Z4024 u8 8) u72 72),Z244,Z244⟩,⟨(R u29 Z1260 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2217,Z6510,Z2217,Z2217⟩,⟨Z2976,(R Z7523 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z509 u76 76),Z4354,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1452,(R Z5387 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2363 109),(R Z6811 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z7680,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4663,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,(R Z5794 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2553 113),Z6966,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1143,(R (R Z4821 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z2052 u8 8),Z6246,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2784,(R Z7273 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R Z294 u72 72),Z4123,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1333,(R Z5107 u103 103),Z1333,Z1333⟩,⟨Z2273,Z6606,Z2273,Z2273⟩,⟨Z2995,Z7544,Z2995,Z2995⟩⟩,⟨⟨(R u12 Z573 12),Z4427,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),Z5460,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6833,Z2435,Z2435⟩,⟨(R u64 Z3283 64),(R (R Z7734 u44 44) u98 98),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4722,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,Z5879,Z1831,Z1831⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7003,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u119 Z1178 119),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u109 Z2110 109),Z6367,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),(R Z7346 u44 44),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4210,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,Z5240,Z1356,Z1356⟩,⟨(R u45 Z2303 45),(R Z6724 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 (R u91 Z3038 91) 127),(R Z7581 u44 44),(R u127 (R u91 Z3038 91) 127),(R u127 (R u91 Z3038 91) 127)⟩⟩,⟨⟨Z689,Z4539,Z689,Z689⟩,⟨(R u93 Z1535 93),Z5549,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6858,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,(R Z7776 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z996,(R (R Z4765 u8 8) u72 72),Z996,Z996⟩,⟨(R Z1868 u98 98),Z6018,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2660,Z7084,Z2660,Z2660⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨Z2742,(R Z7152 u44 44),Z2742,Z2742⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4007 u8 8) u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1226 u8 8),(R (R Z4873 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2187 u98 98),(R Z6454 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2928 113),(R Z7505 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z473 12),Z4313,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u12 Z1425 12),(R Z5343 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),(R Z6772 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3092,(R (R Z7645 u44 44) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u80 Z806 80),Z4616,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6948,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z4807 u8 8) u72 72),Z1127,Z1127⟩,⟨(R Z2000 u55 55),Z6186,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2772,(R Z7231 u44 44),Z2772,Z2772⟩⟩,⟨⟨Z267,(R (R Z4030 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1287 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R (R Z6542 u44 44) u98 98),Z2225,Z2225⟩,⟨Z2983,(R Z7528 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z513 12),Z4362,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1473 29),(R (R Z5395 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6818,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7692 u98 98),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z883,Z4679,Z883,Z883⟩,⟨(R Z1813 u103 103),Z5811,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6976,Z2575,Z2575⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,(R (R Z4827 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2067,Z6262,Z2067,Z2067⟩,⟨(R u119 Z2817 119),Z7308,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z298,Z4156,Z298,Z298⟩,⟨Z1343,Z5158,Z1343,Z1343⟩,⟨Z2280,(R Z6630 u44 44),Z2280,Z2280⟩,⟨(R (R Z3021 u27 27) u63 63),Z7554,(R (R Z3021 u27 27) u63 63),(R (R Z3021 u27 27) u63 63)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4455,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),(R Z6840 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3318,(R (R Z7741 u44 44) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z959,(R (R (R Z4752 u8 8) u72 72) u84 84),Z959,Z959⟩,⟨Z1850,Z5962,Z1850,Z1850⟩,⟨Z2628,(R Z7016 u44 44),Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3889,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1187 119),(R (R Z4855 u8 8) u72 72),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u109 Z2128 109),(R Z6374 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2859,Z7383,Z2859,Z2859⟩⟩,⟨⟨(R Z352 u103 103),Z4227,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1388 91),Z5281,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2314 109),Z6734,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z7591 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z696,Z4544,Z696,Z696⟩,⟨(R u29 Z1556 29),Z5581,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6867 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3363,(R Z7798 u44 44),Z3363,Z3363⟩⟩,⟨⟨Z1000,(R (R Z4770 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u45 Z1873 45),Z6035,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2668,(R Z7088 u44 44),Z2668,Z2668⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1107,Z1107⟩,⟨(R Z1972 u98 98),Z6122,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2750,(R Z7181 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4013 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1242,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1242,Z1242⟩,⟨Z2207,Z6470,Z2207,Z2207⟩,⟨Z2946,(R Z7512 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4326,Z492,Z492⟩,⟨(R u12 Z1429 12),(R (R Z5365 u84 84) u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2339 45),Z6798,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3100 u128 128),Z7654,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4630 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1735,Z5747,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6952 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z4811 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z2776,(R Z7241 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4035 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1316,(R (R Z4898 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2233,(R Z6562 u98 98),Z2233,Z2233⟩,⟨Z2987,Z7533,Z2987,Z2987⟩⟩,⟨⟨(R u91 Z550 91),Z4388,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1483 29),(R Z5412 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6822 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3275 64),Z7707,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z907,Z4702,Z907,Z907⟩,⟨Z1818,(R Z5832 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6984,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,(R (R Z4831 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z2077 u103 103),Z6282,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u127 (R u119 Z2828 119) 127),(R Z7313 u44 44),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨Z316,Z4171,Z316,Z316⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R Z2291 u76 76),Z6666,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R Z3025 u27 27) u63 63),(R Z7568 u98 98),(R (R Z3025 u27 27) u63 63),(R (R Z3025 u27 27) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5485 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2479 80),(R Z6845 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3327,(R (R Z7748 u44 44) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4757 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,Z5982,Z1854,Z1854⟩,⟨Z2648,Z7029,Z2648,Z2648⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3983 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1201,Z1201⟩,⟨Z2154,Z6394,Z2154,Z2154⟩,⟨(R u119 Z2870 119),(R Z7491 u98 98),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u1 Z415 1),Z4239,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1395 91),(R Z5290 u103 103),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2319 109),(R Z6738 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3059 64),Z7618,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z715,Z4553,Z715,Z715⟩,⟨(R Z1627 u16 16),Z5606,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6890,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,(R Z7820 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z1004,(R (R Z4775 u8 8) u72 72),Z1004,Z1004⟩,⟨(R Z1920 u103 103),Z6054,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),Z7093,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1116,Z1116⟩,⟨(R Z1976 u98 98),Z6138,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2760,(R Z7205 u98 98),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1251 u72 72),(R (R Z4883 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2212 u44 44),(R Z6494 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z7516,Z2965,Z2965⟩⟩,⟨⟨Z505,(R Z4338 u103 103),Z505,Z505⟩,⟨(R Z1435 u27 27),(R Z5373 u84 84),(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u109 Z2359 109),Z6803,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7667 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4643 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1770,(R Z5766 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6959,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R (R Z4817 u8 8) u72 72),Z1137,Z1137⟩,⟨Z2035,Z6222,Z2035,Z2035⟩,⟨Z2780,(R Z7258 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z290,(R (R Z4040 u8 8) u72 72),Z290,Z290⟩,⟨Z1327,(R Z5078 u84 84),Z1327,Z1327⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨Z2991,(R Z7539 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u91 Z558 91),Z4407,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1493 93),Z5427,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z6829 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z7718,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z929,Z4712,Z929,Z929⟩,⟨Z1824,Z5863,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6995 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1172 u55 55),(R (R Z4835 u8 8) u72 72),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6358,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2851 64),(R Z7336 u44 44),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4194,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1352,(R Z5205 u84 84),Z1352,Z1352⟩,⟨(R u45 Z2297 45),Z6683,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3031 127),Z7572,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5538,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6851,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,(R Z7769 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z992,(R (R Z4761 u8 8) u72 72),Z992,Z992⟩,⟨Z1864,Z5998,Z1864,Z1864⟩,⟨Z2652,(R Z7058 u98 98),Z2652,Z2652⟩,Z3632⟩⟩,⟨⟨⟨Z139,(R (R Z3990 u8 8) u72 72),Z139,Z139⟩,⟨Z1206,(R (R Z4864 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2159 u44 44),Z6414,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z7495,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1406 91),(R Z5318 u84 84),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z7634,Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),(R Z4591 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1649 80),Z5622,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),Z6903,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,Z7835,Z3434,Z3434⟩⟩,⟨⟨Z1008,(R (R Z4779 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7112,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z6082,Z1946,Z1946⟩,⟨(R u113 Z2726 113),(R Z7129 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z3996 u8 8) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1222 u8 8),(R (R Z4870 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2178,Z6438,Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R Z7502 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,(R Z4300 u84 84),Z466,Z466⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5333 u84 84),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2332 45),Z6761,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,Z7640,Z3086,Z3086⟩⟩,⟨⟨(R u80 Z757 80),Z4608,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),Z6918,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R (R Z4804 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨Z2769,Z7215,Z2769,Z2769⟩⟩,⟨⟨Z247,(R (R Z4027 u8 8) u72 72),Z247,Z247⟩,⟨(R u29 Z1261 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2220,Z6514,Z2220,Z2220⟩,⟨Z2978,(R (R Z7524 u44 44) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z510,Z4356,Z510,Z510⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5388 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z6812,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7688 u98 98),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z5798,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6971,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1144,(R (R Z4822 u8 8) u72 72),Z1144,Z1144⟩,⟨(R Z2053 u8 8),Z6250,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2785,(R Z7275 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),Z4130,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,Z5120,Z1335,Z1335⟩,⟨Z2274,Z6610,Z2274,Z2274⟩,⟨Z2996,(R Z7546 u44 44),Z2996,Z2996⟩⟩,⟨⟨(R u12 Z579 12),Z4435,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1503 29),Z5464,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6834,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 Z3284 64),(R Z7735 u98 98),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z934,Z4723,Z934,Z934⟩,⟨Z1834,Z5899,Z1834,Z1834⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7004,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,(R (R Z4852 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z6369,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,(R (R Z7355 u44 44) u98 98),Z2856,Z2856⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4211,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5243,Z1357,Z1357⟩,⟨(R u45 Z2306 45),Z6725,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3042 127),Z7582,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4540,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),Z5555,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2503 49),Z6860,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3353,(R Z7777 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z997,(R (R Z4766 u8 8) u72 72),Z997,Z997⟩,⟨Z1869,Z6022,Z1869,Z1869⟩,⟨Z2662,(R Z7085 u98 98),Z2662,Z2662⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z6106,Z1960,Z1960⟩,⟨Z2744,Z7165,Z2744,Z2744⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4008 u8 8) u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R (R Z4874 u8 8) u72 72),Z1229,Z1229⟩,⟨(R Z2188 u98 98),Z6458,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2933 113),Z7506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4314,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1426,(R Z5345 u84 84),Z1426,Z1426⟩,⟨(R u45 Z2336 45),Z6793,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3093,(R Z7646 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z807 80),(R Z4623 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z6949 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1128,(R (R Z4808 u8 8) u72 72),Z1128,Z1128⟩,⟨(R Z2001 u55 55),Z6190,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2773,Z7232,Z2773,Z2773⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4031 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z4894 u8 8) u72 72),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2229,(R Z6546 u98 98),Z2229,Z2229⟩,⟨Z2984,(R Z7529 u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u12 Z516 12),Z4364,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1474 29),(R Z5400 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2384 45),(R Z6819 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3209 u125 125),(R Z7694 u98 98),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z894,Z4683,Z894,Z894⟩,⟨(R Z1814 u103 103),Z5812,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6977,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z4828 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2068,(R Z6266 u44 44),Z2068,Z2068⟩,⟨(R u127 (R u119 Z2818 119) 127),(R Z7310 u98 98),(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4159 u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1344,(R Z5169 u103 103),Z1344,Z1344⟩,⟨Z2282,(R Z6634 u44 44),Z2282,Z2282⟩,⟨(R (R Z3022 u27 27) u63 63),Z7555,(R (R Z3022 u27 27) u63 63),(R (R Z3022 u27 27) u63 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4458,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,(R (R Z6841 u44 44) u98 98),Z2472,Z2472⟩,⟨Z3319,(R Z7742 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4753 u8 8) u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1851,Z5966,Z1851,Z1851⟩,⟨Z2643,(R Z7017 u44 44),Z2643,Z2643⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3979 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u119 Z1190 119),(R (R Z4856 u8 8) u72 72),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2133,Z6378,Z2133,Z2133⟩,⟨(R u64 Z2860 64),Z7390,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z406,Z4231,Z406,Z406⟩,⟨(R u91 Z1389 91),Z5282,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2315 109),Z6735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3053 64),Z7599,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4546,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5584,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,Z7803,Z3373,Z3373⟩⟩,⟨⟨Z1001,(R (R Z4771 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u45 Z1885 45),Z6038,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2671,Z7089,Z2671,Z2671⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1108,Z1108⟩,⟨(R Z1973 u98 98),Z6126,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2751,Z7202,Z2751,Z2751⟩⟩,⟨⟨Z218,(R (R Z4014 u8 8) u72 72),Z218,Z218⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2209,Z6474,Z2209,Z2209⟩,⟨Z2958,Z7513,Z2958,Z2958⟩⟩,⟨⟨Z502,Z4327,Z502,Z502⟩,⟨(R u12 Z1430 12),(R Z5369 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2356 109),(R Z6799 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3101 u128 128),Z7661,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4635 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1736,Z5748,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6953,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z4813 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2031,(R Z6206 u44 44),Z2031,Z2031⟩,⟨Z2777,Z7245,Z2777,Z2777⟩⟩,⟨⟨Z281,(R (R Z4036 u8 8) u72 72),Z281,Z281⟩,⟨Z1321,(R (R Z4899 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2235,Z6570,Z2235,Z2235⟩,⟨Z2988,Z7534,Z2988,Z2988⟩⟩,⟨⟨(R u91 Z554 91),(R Z4392 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1485 93),(R Z5413 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6823,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3276 64),(R Z7712 u44 44),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z908,Z4703,Z908,Z908⟩,⟨Z1819,Z5840,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6986,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1169,(R (R Z4832 u8 8) u72 72),Z1169,Z1169⟩,⟨(R (R Z2078 u72 72) u103 103),Z6286,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7314,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨Z320,Z4175,Z320,Z320⟩,⟨Z1348,(R Z5193 u84 84),Z1348,Z1348⟩,⟨(R Z2292 u76 76),Z6678,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u127 Z3026 127),Z7569,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4522 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5486 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u128 128),Z6848,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3328,(R (R Z7749 u44 44) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4758 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1861,Z5986,Z1861,Z1861⟩,⟨Z2649,Z7039,Z2649,Z2649⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3984 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,(R (R Z4861 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2156,Z6402,Z2156,Z2156⟩,⟨(R u119 Z2872 119),Z7492,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1396 91),(R Z5313 u84 84),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2321 109),Z6739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,Z7620,Z3061,Z3061⟩⟩,⟨⟨Z722,Z4556,Z722,Z722⟩,⟨Z1643,Z5608,Z1643,Z1643⟩,⟨(R u113 Z2512 113),Z6892,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z7821 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z1005,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1005,Z1005⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R Z2678 u84 84),Z7095,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1117,(R (R Z4799 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1981,(R Z6142 u44 44),Z1981,Z1981⟩,⟨Z2762,Z7206,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4884 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2213 u44 44),Z6498,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2970,Z7517,Z2970,Z2970⟩⟩,⟨⟨(R Z506 u76 76),(R Z4339 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u91 Z1440 91),(R Z5378 u84 84),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2360 109),Z6806,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7670 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4651,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1782,Z5772,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6962,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1138,Z1138⟩,⟨Z2038,Z6226,Z2038,Z2038⟩,⟨Z2781,Z7262,Z2781,Z2781⟩⟩,⟨⟨Z291,(R (R Z4042 u8 8) u72 72),Z291,Z291⟩,⟨Z1328,(R Z5079 u84 84),Z1328,Z1328⟩,⟨Z2269,Z6582,Z2269,Z2269⟩,⟨Z2992,Z7540,Z2992,Z2992⟩⟩,⟨⟨(R Z560 u76 76),Z4414,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6830,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R u64 Z3280 64),Z7720,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4714,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,Z5864,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6996 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u55 55),(R (R Z4836 u8 8) u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2083,(R Z6362 u98 98),Z2083,Z2083⟩,⟨Z2852,Z7337,Z2852,Z2852⟩⟩,⟨⟨(R Z325 u8 8),Z4196,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,(R Z5206 u84 84),Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z6719,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 (R u91 Z3032 91) 127),Z7573,(R u127 (R u91 Z3032 91) 127),(R u127 (R u91 Z3032 91) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4531,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5539,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z6853,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩,⟨⟨Z993,(R (R Z4762 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1865 u98 98),(R Z6002 u44 44),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2653,Z7059,Z2653,Z2653⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z3991 u8 8) u72 72),Z141,Z141⟩,⟨Z1210,(R (R Z4865 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2165,Z6418,Z2165,Z2165⟩,⟨Z2879,Z7496,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z452 65),(R Z4270 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u91 Z1407 91) u95 95),(R (R Z5319 u84 84) u103 103),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6743,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 Z3070 64),Z7635,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4595,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5629 u103 103),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6907 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z7846,Z3437,Z3437⟩⟩,⟨⟨Z1009,(R (R Z4780 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1937,(R Z6074 u44 44),Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R Z7121 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6090,Z1947,Z1947⟩,⟨Z2734,Z7137,Z2734,Z2734⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4000 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1224 u8 8),(R (R Z4871 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2184 u98 98),Z6442,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2921 113),Z7503,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4304 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,(R Z5336 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z6770,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3087,(R Z7643 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z759 80),Z4611,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6946,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1122,Z1122⟩,⟨(R Z1998 u55 55),Z6178,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2770,Z7224,Z2770,Z2770⟩⟩,⟨⟨Z255,(R (R Z4028 u8 8) u72 72),Z255,Z255⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z4890 u8 8) u72 72),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2223,(R Z6534 u98 98),Z2223,Z2223⟩,⟨Z2979,(R Z7525 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R Z511 u76 76),Z4358,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),Z6813,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7689 u98 98),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4667,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,Z5803,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6972 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,(R (R Z4823 u8 8) u72 72),Z1145,Z1145⟩,⟨(R Z2055 u8 8),(R Z6254 u98 98),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2786,Z7280,Z2786,Z2786⟩⟩,⟨⟨(R Z296 u72 72),Z4147,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,Z5125,Z1336,Z1336⟩,⟨Z2276,Z6618,Z2276,Z2276⟩,⟨Z2998,(R Z7547 u44 44),Z2998,Z2998⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4439 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,Z6836,Z2466,Z2466⟩,⟨(R u64 (R Z3289 u63 63) 64),(R Z7736 u98 98),(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z7009 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1181 119),(R (R Z4853 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u109 Z2116 109),Z6370,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2857 64),(R Z7357 u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4219,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R u45 Z2312 45),Z6726,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u91 Z3043 91) 127),Z7583,(R u127 (R u91 Z3043 91) 127),(R u127 (R u91 Z3043 91) 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4542,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1552,Z5557,Z1552,Z1552⟩,⟨(R u49 Z2505 49),(R Z6863 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7789,Z3357,Z3357⟩⟩,⟨⟨Z998,(R (R (R Z4768 u8 8) u72 72) u84 84),Z998,Z998⟩,⟨(R Z1870 u98 98),Z6030,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2665,Z7086,Z2665,Z2665⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1091,Z1091⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z2748,Z7174,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4011 u8 8) u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1231,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1231,Z1231⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7507,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨(R u12 Z1427 12),(R Z5349 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2337 45),Z6794,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3094,Z7652,Z3094,Z3094⟩⟩,⟨⟨(R u80 Z813 80),(R Z4625 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1733,Z5744,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6950,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R (R Z4809 u8 8) u72 72),Z1131,Z1131⟩,⟨(R Z2002 u55 55),(R Z6194 u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2774,Z7235,Z2774,Z2774⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4032 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z4895 u8 8) u72 72),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2231,(R Z6550 u98 98),Z2231,Z2231⟩,⟨Z2985,Z7531,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z517 12),Z4378,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1476 29),(R Z5401 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6820,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7697,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z905,Z4687,Z905,Z905⟩,⟨Z1815,Z5814,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6979,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3528⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3850,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1154,(R (R Z4829 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2070,Z6270,Z2070,Z2070⟩,⟨(R u119 Z2820 119),Z7311,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z300,Z4163,Z300,Z300⟩,⟨Z1345,(R Z5170 u103 103),Z1345,Z1345⟩,⟨Z2285,Z6654,Z2285,Z2285⟩,⟨(R Z3023 u27 27),Z7559,(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨Z618,Z4459,Z618,Z618⟩,⟨(R u29 Z1509 29),Z5478,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R Z6842 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,(R Z7743 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z962 u27 27),(R (R Z4754 u8 8) u72 72),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨Z2645,Z7022,Z2645,Z2645⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u119 Z1193 119),(R (R Z4857 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,⟨(R u119 Z2867 119),Z7489,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u1 Z408 1),Z4234,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1390 91),Z5283,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2317 109),Z6736,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,Z7606,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z709 80),Z4547,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7810,Z3375,Z3375⟩⟩,⟨⟨Z1002,(R (R Z4773 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2675,Z7090,Z2675,Z2675⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1111,Z1111⟩,⟨Z1974,(R Z6130 u98 98),Z1974,Z1974⟩,⟨Z2754,Z7203,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4015 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1249 u84 84),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2210 u44 44),Z6482,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2959,Z7514,Z2959,Z2959⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u12 Z1432 12),(R Z5370 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3103 u128 128),Z7662,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4639 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1737,Z5750,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6954,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R (R Z4815 u8 8) u72 72),Z1135,Z1135⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨Z2778,(R (R Z7250 u44 44) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z282,(R (R Z4038 u8 8) u72 72),Z282,Z282⟩,⟨Z1322,(R (R Z4901 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2237,(R Z6574 u44 44),Z2237,Z2237⟩,⟨Z2989,Z7536,Z2989,Z2989⟩⟩,⟨⟨(R u91 Z555 91),Z4399,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1486 93),(R Z5415 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6824,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3277 64),(R Z7713 u44 44),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z926,Z4710,Z926,Z926⟩,⟨Z1821,Z5847,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6987,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u55 55),(R (R Z4833 u8 8) u72 72),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6350,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u119 (R Z2836 u103 103) 119),Z7315,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨(R Z321 u8 8),Z4179,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1349,(R Z5194 u84 84),Z1349,Z1349⟩,⟨(R Z2293 u76 76),Z6681,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u91 Z3029 91),Z7570,(R u91 Z3029 91),(R u91 Z3029 91)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5503,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z6849 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z7754 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z990,(R (R Z4759 u8 8) u72 72),Z990,Z990⟩,⟨Z1862,(R Z5990 u98 98),Z1862,Z1862⟩,⟨Z2650,Z7050,Z2650,Z2650⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,(R (R Z4862 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2157 u44 44),Z6406,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u119 Z2873 119),Z7493,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1400 91),(R Z5316 u84 84),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3063 64),Z7625,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨(R u80 Z1644 80),Z5618,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2513 113),(R Z6894 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3432,(R Z7825 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z1006,(R (R Z4777 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1925,(R Z6062 u98 98),Z1925,Z1925⟩,⟨(R Z2679 u84 84),Z7101,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,(R (R Z4800 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨Z2763,Z7207,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4885 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2214 u44 44),Z6502,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2973,Z7519,Z2973,Z2973⟩⟩,⟨⟨(R Z507 u76 76),(R Z4340 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u91 Z1443 91),(R Z5379 u84 84),(R u91 Z1443 91),(R u91 Z1443 91)⟩,⟨(R u109 Z2361 109),Z6807,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z7671 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4659,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1783,(R Z5792 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2550 113),(R Z6964 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z4819 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2044,Z6238,Z2044,Z2044⟩,⟨Z2782,Z7269,Z2782,Z2782⟩⟩,⟨⟨Z292,(R (R Z4043 u8 8) u72 72),Z292,Z292⟩,⟨Z1330,Z5092,Z1330,Z1330⟩,⟨Z2270,Z6590,Z2270,Z2270⟩,⟨Z2993,Z7541,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z567 12),Z4415,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6831,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3281 64),Z7725,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4715,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z5866,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1175,(R (R Z4849 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6365,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z7338,Z2853,Z2853⟩⟩,⟨⟨Z343,Z4199,Z343,Z343⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z6721 u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u91 Z3035 91),Z7575,(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨(R u93 Z1533 93),Z5540,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R Z6856 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3341,Z7771,Z3341,Z3341⟩⟩,⟨⟨Z994,(R (R Z4763 u8 8) u72 72),Z994,Z994⟩,⟨(R Z1866 u98 98),Z6006,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2654,Z7082,Z2654,Z2654⟩,Z3635⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z3992 u8 8) u72 72),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1212,(R (R Z4866 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2166,(R Z6422 u44 44),Z2166,Z2166⟩,⟨Z2882,Z7498,Z2882,Z2882⟩⟩,⟨⟨Z459,(R Z4280 u84 84),Z459,Z459⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5320 u84 84),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨Z2329,Z6745,Z2329,Z2329⟩,⟨(R Z3076 u44 44),(R Z7636 u44 44),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z748 u16 16),Z4599,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6908,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩,⟨⟨Z1042,(R (R Z4781 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1940,(R Z6075 u44 44),Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7122,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30537 ok30537)
