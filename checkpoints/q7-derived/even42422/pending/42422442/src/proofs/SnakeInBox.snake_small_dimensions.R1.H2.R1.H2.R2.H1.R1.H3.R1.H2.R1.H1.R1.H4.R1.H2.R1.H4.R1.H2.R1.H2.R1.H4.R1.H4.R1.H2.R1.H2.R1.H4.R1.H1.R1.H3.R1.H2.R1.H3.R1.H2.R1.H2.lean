import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26872 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 90170355925028) (lf 14430134419) (lf 14430134419)) (lf 68727329169461)) (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1135024765116842070) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 1062963871671484496) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 118209782145159) (lf 1144037459110920259) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 9371954895824997842998) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 882783596988366862) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 139649654702126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047012361) (lf 1107970729612066824) (lf 7047012361) (lf 7047012361)) (node (lf 139104127639725) (lf 8560226106682844512324) (lf 139104127639725) (lf 139104127639725)) (lf 3482023))) (node (node (node (lf 1597587) (lf 819740898585133084) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 963862689837924382) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 1044926383417786406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826975031351)) (node (node (lf 918828892453707914) (lf 1008905279020490804) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 8523603999) (lf 1071986464089030764) (lf 8523603999) (lf 8523603999)) (lf 2072769)) (node (node (lf 5973155849) (lf 131951865233436) (lf 5973155849) (lf 5973155849)) (node (lf 8523341879) (lf 9371909865326282195008) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 10847144912192639614982) (lf 138550679928886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679563) (lf 1130533258238197772) (lf 1679563) (lf 1679563)) (node (lf 9298240007367613317292) (lf 1062968266563715142) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 810734798842003486) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 729175) (lf 138001863196740) (lf 729175) (lf 729175)) (lf 135805189939383)) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 8855247898978539700270) (lf 499739) (lf 499739)) (node (lf 1585320401323098192) (lf 7969741112153366380552) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3383707)) (node (node (lf 10537312397) (lf 11544100908) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 1135039055815114836) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 7969876235535350530084) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 128104447402149) (lf 15033172052) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960662733) (lf 1130493676355878932) (lf 130306960662733) (lf 130306960662733)) (lf 16040911023) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 112163273637964) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 1144008874627416108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 138003205521478) (lf 1810587) (lf 1810587)) (lf 15638143161)) (node (node (lf 98966516703378) (lf 117660831105108) (lf 98966516703378) (lf 98966516703378)) (node (lf 1466523) (lf 9372080992216517935150) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1062924286098456584) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 15033680028) (lf 112161729380396) (lf 15033680028) (lf 15033680028)) (node (lf 125358017388738) (lf 1130511267736879112) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906726091) (lf 7674728341350577111096) (lf 15906726091) (lf 15906726091)) (lf 3162467)) (node (node (lf 90068884478223274941366282) (lf 7526983236581629083676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978771065159822) (lf 1130504671606538262) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507192074449) (lf 13087719478)))) (node (node (node (node (lf 1138821) (lf 16912769148) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 9371810766343270563868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1044925283906158628) (lf 64327403610181) (lf 64327403610181)) (lf 16980549875)) (node (node (lf 9887652997285959254020) (lf 878307492130979886) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015642742935) (lf 7527055302971760164908) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 1062968269717995608) (lf 8389369885) (lf 8389369885)) (lf 17114783983)) (node (node (lf 963870385950048390) (lf 1144052856904466556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 7896125303430559924288) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 7969669061156398088212) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 125905692598437) (lf 12080283700) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159877) (lf 738675560435449868) (lf 7047159877) (lf 7047159877)) (node (lf 139104396091597) (lf 8560262135479863541828) (lf 139104396091597) (lf 139104396091597)) (lf 3277173))) (node (node (node (lf 4630585349) (lf 89620667334684) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 774706002963824670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568621101266) (lf 1130511270958104632) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114783987)) (node (node (lf 9961448981879698046982) (lf 1144013272338382900) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107974313) (lf 9371810775139363586092) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 639585918575034376) (lf 1827031) (lf 1827031)) (lf 1974465)) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 963882476215369804) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 936831191234428950) (lf 7986815079) (lf 7986815079)) (lf 3260743)) (node (node (lf 100616656707719) (lf 117660629778496) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 738675560569667598) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 1099005860212703302) (lf 69826438324271) (lf 69826438324271)) (lf 3359103))) (node (node (node (lf 1105927) (lf 89620801552414) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 794713) (lf 1130522266879852612) (lf 794713) (lf 794713)) (lf 2023641)) (node (node (lf 14161436819) (lf 1135012670153392192) (lf 14161436819) (lf 14161436819)) (node (lf 1007679) (lf 8264961095818015064110) (lf 1007679) (lf 1007679)) (node (lf 15101305041) (lf 7969822176946659196936) (lf 15101305041) (lf 15101305041)) (lf 3244303)) (node (node (lf 10551960965571011592206) (lf 12886278208) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 85221278965768) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 8560226089090658467876) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359067)) (node (node (lf 101716168319113) (lf 123159664394326) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 85222083837972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946281) (lf 1376419))) (node (node (node (lf 9195012228) (lf 139649252352126) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759956) (lf 1008905283852566580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 129752774836294) (lf 1826971) (lf 1826971)) (lf 2072827)) (node (node (lf 2080563207) (lf 131948912214083) (lf 2080563207) (lf 2080563207)) (node (lf 2056347) (lf 7896125296833490157620) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 15033958556) (lf 131952938975276) (lf 15033958556) (lf 15033958556)) (node (lf 6912925767) (lf 1130517864806744072) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 1107986671322316856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923)) (node (node (lf 11745452171) (lf 864783497901375516) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 972862741730230294) (lf 6510223437) (lf 6510223437)) (lf 16175145169) (lf 13087801408)))) (node (node (node (node (lf 1138823) (lf 17047249022) (lf 1138823) (lf 1138823)) (node (lf 3154436111) (lf 9298077833243826683932) (lf 3154436111) (lf 3154436111)) (node (lf 102762089264516544363790356) (lf 1071946881670430756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549813)) (node (node (lf 112711552835723) (lf 819754099167117364) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 1130537661385048152) (lf 16980353229) (lf 16980353229)) (lf 17114833089)) (node (node (lf 3825393685) (lf 95667980976156) (lf 3825393685) (lf 3825393685)) (node (lf 16980091037) (lf 963875879145603136) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352457) (lf 882790748511567884) (lf 5973352457) (lf 5973352457)) (node (lf 139104127590573) (lf 8707908145663846449220) (lf 139104127590573) (lf 139104127590573)) (lf 3277175))) (node (node (node (lf 4630814725) (lf 1080971123422527516) (lf 4630814725) (lf 4630814725)) (node (lf 7583834159) (lf 6715398556030482104350) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568621101206) (lf 1130522266074546232) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 17114783927)) (node (node (lf 96217938911367) (lf 100066497560630) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639145) (lf 9298077842039919706156) (lf 12416639145) (lf 12416639145)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975)) (lf 3162371)) (node (node (lf 1286299) (lf 105563719991326) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 8855401037858544992332) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 8560226081394077073430) (lf 7449927751) (lf 7449927751)) (lf 3260747)) (node (node (lf 127005875364007) (lf 139650862661696) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 137998239318030) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 8781623070961850581072) (lf 132507192090799) (lf 132507192090799)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 1135014319085289502) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 9298239963929923944478) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 1130533261996294212) (lf 761939) (lf 761939)) (lf 2007273)) (node (node (lf 46731190509587) (lf 963882483530252364) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548459) (lf 864786791604420654) (lf 1548459) (lf 1548459)) (node (lf 1843417) (lf 7969876220142187741192) (lf 1843417) (lf 1843417)) (lf 3375389)) (node (node (lf 12819095703) (lf 15033761888) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 698140414741495816) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 7674728331454972461094) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 828755251310133384) (lf 131956428636256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898083468) (lf 1044920335634071572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194665) (lf 13087637548))) (node (node (node (lf 11275411588) (lf 810742495423397932) (lf 11275411588) (lf 11275411588)) (node (lf 1499191) (lf 1008906383364194358) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 134150821412934) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 30238650327047) (lf 139651063988308) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575901) (lf 9372026952319524274228) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 8781623031379431981064) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 417827) (lf 100067235512366) (lf 417827) (lf 417827)) (node (lf 5973270597) (lf 1130522262853320712) (lf 5973270597) (lf 5973270597)) (node (lf 68727060930605) (lf 936856480001867844) (lf 68727060930605) (lf 68727060930605)) (lf 3195245)) (node (node (lf 7315234859) (lf 6641602571436743295004) (lf 7315234859) (lf 7315234859)) (node (lf 15101206733) (lf 1071941933532561430) (lf 15101206733) (lf 15101206733)) (lf 16443662547) (lf 1335380)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 783718704742776862) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 91269867552806) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 112711552966797) (lf 98966985932852) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447)) (lf 17114734785)) (node (node (lf 5973155863) (lf 112160655638556) (lf 5973155863) (lf 5973155863)) (node (lf 4362592287) (lf 1144019866924777536) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 8560226080294565445652) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 8412526037914533249156) (lf 12214501430) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 972862741059141644) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 1062963868517138502) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 1144021518205829148) (lf 13221568645) (lf 13221568645)) (node (lf 167133283991596) (lf 8855256897381701435422) (lf 167133283991596) (lf 167133283991596)) (node (lf 5973401685) (lf 1130537659237564472) (lf 5973401685) (lf 5973401685)) (lf 140204310421687)) (node (node (lf 783713206178758790) (lf 1135007172595253302) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526441) (lf 9298239971626505338924) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 7674521149379438624776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3449251)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663)) (lf 3457357)) (node (node (lf 8486322021408760414342) (lf 131955086458956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 1130531059349127182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 9076843033735778336848) (lf 16175194287) (lf 16175194287)) (lf 117660831105059))) (node (node (node (lf 9597689991) (lf 95668787241006) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 810742502201393196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 114359611818054) (lf 1827037) (lf 1827037)) (lf 16443580601)) (node (node (lf 46732801187861) (lf 1135019269370642508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 7896125293534955274286) (lf 1564843) (lf 1564843)) (node (lf 942147) (lf 9076680864566774104072) (lf 942147) (lf 942147)) (lf 3522845)) (node (node (lf 15100797085) (lf 95669054717996) (lf 15100797085) (lf 15100797085)) (node (lf 5704884293) (lf 1130494775062216712) (lf 5704884293) (lf 5704884293)) (node (lf 7449976939) (lf 7969930279830390702118) (lf 7449976939) (lf 7449976939)) (lf 3473761)) (node (node (lf 1044936279962468488) (lf 139654083887216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040845455) (lf 1098963531162615828) (lf 16040845455) (lf 16040845455)) (lf 132507192107241) (lf 12080930868))) (node (node (node (lf 5033287691) (lf 918841537910636588) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258007) (lf 105564391243840) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 972891879123910736) (lf 6510321749) (lf 6510321749)) (lf 14020088513050138345532)) (node (node (lf 118209782145171) (lf 1135024766928781398) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 9298077847537477845046) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 7047094343) (lf 1130533257969762312) (lf 7047094343) (lf 7047094343)) (node (lf 110016382146554406048989228) (lf 1071964470836248644) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211631)) (node (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 828752501791981604) (lf 1728595) (lf 1728595)) (lf 16309182643) (lf 14362001475))))) (node (node (node (node (node (lf 286731) (lf 16107462768) (lf 286731) (lf 286731)) (node (lf 846771849111306380) (lf 7896071240443822080028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 137999715713060) (lf 16309182611) (lf 16309182611)) (lf 13724936101522781798484)) (node (node (lf 7453250302387237781643) (lf 1080971124496269356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 1144031964371599446) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902398014)) (node (node (lf 819742003734659206) (lf 1135039060579942512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 9298239977124063477814) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 8560172033800502018062) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 10773348927598900822020) (lf 100067638165556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973352517) (lf 1130538755527983112) (lf 5973352517) (lf 5973352517)) (node (lf 130307900154029) (lf 8707800059272789360708) (lf 130307900154029) (lf 130307900154029)) (lf 3178869))) (node (node (node (lf 7158066364012550996100) (lf 878301993364799516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 1080956280149770270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 1130531060959739942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 65427854778423)) (node (node (lf 918828892453707908) (lf 1080971125033140276) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543157) (lf 864785692092792876) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 1099008061853302892) (lf 15101321431) (lf 15101321431)) (lf 16980517057)) (node (node (lf 1261056275651919880) (lf 138548935098396) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228243487) (lf 9298239982621621616704) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 8560117995003019984918) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293509)) (node (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 1071941932861472780) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1098997064119550022) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 819744752982736926) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 918821191039942686) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 936856485035114564) (lf 6510288981) (lf 6510288981)) (lf 9372058511608756486326)) (node (node (lf 14161191059) (lf 105564055699520) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 9371756733043346669614) (lf 1007677) (lf 1007677)) (node (lf 15101321425) (lf 7231952413996934955016) (lf 15101321425) (lf 15101321425)) (lf 3178765)) (node (node (lf 14832345237) (lf 11678318638) (lf 14832345237) (lf 14832345237)) (node (lf 1581245) (lf 1144046255204073556) (lf 1581245) (lf 1581245)) (node (lf 16577781927) (lf 936838887815823396) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 101716168335497) (lf 16107044948) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323533) (lf 747682760227078164) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 11275624532) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 810743601713020974) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 127550328717339) (lf 1827027) (lf 1827027)) (lf 1108019664322756792)) (node (node (lf 98966046916740) (lf 123156241842260) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056371) (lf 7896026217641687826484) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1071931485487415304) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 123158188507292) (lf 11543412780) (lf 123158188507292) (lf 123158188507292)) (node (lf 112163408068740) (lf 85221278531592) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726059) (lf 7969876246530466807864) (lf 15906726059) (lf 15906726059)) (lf 3195235)) (node (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 130856783577230) (lf 882790749182656534) (lf 130856783577230) (lf 130856783577230)) (lf 16175194321) (lf 12885426211)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 918820091528314908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 1130531060825522212) (lf 64327403610133) (lf 64327403610133)) (lf 16443662517)) (node (node (lf 9887797121270128132100) (lf 918841538044854318) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1130533263338471512) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054)) (node (node (lf 963870386419851398) (lf 86871887822876) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091061) (lf 8855355995265201438784) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 7674584206371291693076) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 99517145063557) (lf 117659824472116) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 1130493675819008012) (lf 5973254153) (lf 5973254153)) (node (lf 139104396091565) (lf 8707836088069808390212) (lf 139104396091565) (lf 139104396091565)) (lf 3162487))) (node (node (node (lf 2483134469) (lf 107212853379100) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 7895981169550786134046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878962176150) (lf 101165472202808) (lf 999917878962176150) (lf 999917878962176150)) (lf 16577880279)) (node (node (lf 96217938911371) (lf 1144013269854871604) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 918828887621337132) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 8559928836122088685576) (lf 17114587351) (lf 17114587351)) (lf 1843393)) (node (node (lf 237595) (lf 95668115193886) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 1080976068271833164) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 972859988790263830) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1130504671069667342) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 1108013059601662022) (lf 69826438291503) (lf 69826438291503)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 86867056287774) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 1080950779504394270) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 1044942876092203076) (lf 15101272279) (lf 15101272279)) (lf 2023609)) (node (node (lf 7748434236364146507923) (lf 1144021520621748288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 8855256906177794457646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 8560117987306438590472) (lf 1843421) (lf 1843421)) (lf 3326223)) (node (node (lf 10551960982613777399830) (lf 13691584588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 9002947946860493013028) (lf 16175145191) (lf 16175145191)) (lf 3391835)) (node (node (lf 128105521160357) (lf 131955757547606) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707800064226900869260) (lf 137998641971220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257) (lf 1597608))) (node (node (node (lf 92368171745412) (lf 139651064332414) (lf 92368171745412) (lf 92368171745412)) (node (lf 9002839869819446395028) (lf 1080962877890625588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 138004547862598) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 3691241495) (lf 131954482479188) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150015983770) (lf 8855355988668131672116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 303139) (lf 138550008840236) (lf 303139) (lf 303139)) (node (lf 5839052807) (lf 972852292208517128) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 7969930289725995352120) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 15772016811) (lf 918826693429919772) (lf 15772016811) (lf 15772016811)) (node (lf 7583965261) (lf 1130522263792844822) (lf 7583965261) (lf 7583965261)) (lf 1085498367919587536) (lf 13691543628)))) (node (node (node (node (lf 1204359) (lf 734173611149213724) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 9371864809538799108124) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1130537657895387172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547829)) (node (node (lf 95118293049477) (lf 864790095440904244) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 8855247897879028072492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 1062977065811017832) (lf 14832738461) (lf 14832738461)) (lf 2089201)) (node (node (lf 5972877333) (lf 98966515908636) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 1008911876090396736) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 7969876226739257507860) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 125906229436549) (lf 139650057355316) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094281) (lf 85221546967052) (lf 7047094281) (lf 7047094281)) (node (lf 130307497500845) (lf 8781695121958818873412) (lf 130307497500845) (lf 130307497500845)) (lf 3342711))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 9463472261) (lf 9463472261)) (node (lf 7583834157) (lf 7527055295275178770462) (lf 7583834157) (lf 7583834157)) (node (lf 1108007568553951382) (lf 1130531062167699512) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577781975)) (node (node (lf 10671480967) (lf 100061195821110) (lf 10671480967) (lf 10671480967)) (node (lf 106115288703145) (lf 9371864818334892130348) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587295) (lf 7969660047360073564168) (lf 17114587295) (lf 17114587295)) (lf 3187075)) (node (node (lf 1302683) (lf 112160789856286) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 9298122895628379537484) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 9076734915458884042774) (lf 7449927719) (lf 7449927719)) (lf 3293515)) (node (node (lf 127005338427527) (lf 13690896460) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162573) (lf 936833944174329870) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 9076770976141740277840) (lf 16175194343) (lf 16175194343)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 1144003926154002462) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 9372026940224896368670) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 1071964473856475204) (lf 778323) (lf 778323)) (lf 2007257)) (node (node (lf 3557007381) (lf 1008918477656555596) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 8855301942174068244526) (lf 1548443) (lf 1548443)) (node (lf 1843409) (lf 8560172030501967134728) (lf 1843409) (lf 1843409)) (lf 3391773)) (node (node (lf 12819095695) (lf 16107503728) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 738675560167014408) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 7969876236634862157862) (lf 15638241449) (lf 15638241449)) (lf 3375457)) (node (node (lf 1044936279962468516) (lf 138553498501216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040730827) (lf 1130531059751780372) (lf 16040730827) (lf 16040730827)) (lf 7584194641) (lf 11678277678))) (node (node (node (lf 1006739467) (lf 878307491996762156) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 1080963977402253366) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 138005084799046) (lf 1663131) (lf 1663131)) (lf 14020088513050675347548)) (node (node (lf 47832447049751) (lf 1008923977362178134) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 7527136373262611120182) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 9002983960264349253640) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 1351843) (lf 105564793733166) (lf 1351843) (lf 1351843)) (node (lf 7047012421) (lf 1044920334828765192) (lf 7047012421) (lf 7047012421)) (node (lf 62129722466349) (lf 972885277557702724) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)) (node (node (lf 3020201997) (lf 7084324429206577840156) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 1130534358420930582) (lf 16174948557) (lf 16174948557)) (lf 16443662515) (lf 688195)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 810740302507048990) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254295) (lf 137999849930790) (lf 65426915254295) (lf 65426915254295)) (lf 69826975260759)) (node (node (lf 774704907278172292) (lf 98961684193332) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 819749695819005996) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 1130537662458789992) (lf 6510338079) (lf 6510338079)) (lf 17114603713)) (node (node (lf 3825377289) (lf 10469670940) (lf 3825377289) (lf 3825377289)) (node (lf 8523358271) (lf 8265105220901695832128) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 7674584207470803320854) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181279307) (lf 1044920335097200652) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 1098992666072973382) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 92369916772382) (lf 10000375941) (lf 10000375941)) (node (lf 167133284139052) (lf 7527136360068471586846) (lf 167133284139052) (lf 167133284139052)) (node (lf 5973401685) (lf 1130538758749208632) (lf 5973401685) (lf 5973401685)) (lf 135805995245751)) (node (node (lf 3422724115) (lf 1135007169977540662) (lf 3422724115) (lf 3422724115)) (node (lf 864792845495992488) (lf 9372080991117006307372) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401457348696) (lf 7969669054559328321544) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 131951999451166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1080981565829988436) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 7674674287159932289060) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 8486322024707295297670) (lf 138552156323916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1062934733740933134) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 8781713142954398154832) (lf 17114718443) (lf 17114718443)) (lf 131954482479139))) (node (node (node (lf 10134560903) (lf 100066833752118) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 918828893258481708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 138002668585030) (lf 1810643) (lf 1810643)) (lf 1908953)) (node (node (lf 99516339626131) (lf 1144026466477916236) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 9298077843139431333934) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 936823494653034504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 15101075615) (lf 98967589650476) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 828747552714588168) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742795) (lf 8560226090190170095654) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 1044936279962452104) (lf 139654889193596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130856783577290) (lf 1130537656821645332) (lf 130856783577290) (lf 130856783577290)) (lf 16175194349) (lf 12080144436))) (node (node (node (lf 9597722763) (lf 94568939421740) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 963875884648546368) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1130522267685158992) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 100615985488007) (lf 1144031966183538774) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 9371864823832450269238) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (lf 3195179)) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 1071941932593037320) (lf 5436399625) (lf 5436399625)) (node (lf 132507057873101) (lf 1098986069003124804) (lf 132507057873101) (lf 132507057873101)) (lf 3285391)) (node (node (lf 95119232770189) (lf 7527082315773431414812) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130504672546062372) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138) (lf 14362894422))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107044931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 8855301932278463594524) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1089988771729391762) (lf 972867689868099620) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 13724936101522781798452)) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1144052855092527228) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 1044953871208480856) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102)) (node (node (lf 963857191810515078) (lf 1144052854756982908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 9372080996614564446262) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 6789077440436839301140) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094341) (lf 698136016963354636) (lf 7047094341) (lf 7047094341)) (node (lf 132507057823949) (lf 9002947964452679057476) (lf 132507057823949) (lf 132507057823949)) (lf 3195253))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 1144006674933071902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 1062940781927301158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13798732086116386390070)) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 1405158271937331252) (lf 8855301941074556616748) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843423) (lf 1130538762373087342) (lf 1843423) (lf 1843423)) (lf 16980385985)) (node (node (lf 1261056277933637652) (lf 139648446742556) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8523341871) (lf 9372026958916594040896) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 9076626829067826954262) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 96218610196615) (lf 112163071557696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1925323) (lf 1098963530625744908) (lf 1925323) (lf 1925323)) (node (lf 69826572574827) (lf 1108004263508508742) (lf 69826572574827) (lf 69826572574827)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 819741998096760862) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 7896125284738862252062) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 1130517868833275972) (lf 6510288981) (lf 6510288981)) (lf 2023669)) (node (node (lf 12013723795) (lf 105558753960000) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 828737102924939272) (lf 1843423) (lf 1843423)) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 12080971828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581241) (lf 1144052852273938516) (lf 1581241) (lf 1581241)) (node (lf 1108016365787996326) (lf 972867685371658276) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490135)) (node (node (lf 128105521160359) (lf 16912449620) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 1130504671472320532) (lf 130305886822541) (lf 130305886822541)) (lf 9372026984762366017710) (lf 10603749406))) (node (node (node (lf 1122313) (lf 123158389915744) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 819750800967778350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 127553751547974) (lf 1827019) (lf 1827019)) (lf 1024123)) (node (node (lf 98966516703364) (lf 123158389325908) (lf 98966516703364) (lf 98966516703364)) (node (lf 1400987) (lf 9371765743541136310324) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1098953083654291464) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 123158188507292) (lf 117659287601196) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026932878448541828) (lf 137997836664840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 936849882932101176) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 11611234443) (lf 9371657643955939688476) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 85222218055702) (lf 130856783528078) (lf 130856783528078)) (lf 16175177961) (lf 12886237248)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 7896125283639350624284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1062939682415673380) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 95118293049483) (lf 107214061338670) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 1071975468972752984) (lf 16980386013) (lf 16980386013)) (lf 2089213)) (node (node (lf 7896026205551422750854) (lf 11275567132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 9298077853035035983936) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 7674674278363839266836) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (node (lf 7046995977) (lf 747682759690207244) (lf 7046995977) (lf 7046995977)) (node (lf 132507057627309) (lf 9002983993249698086980) (lf 132507057627309) (lf 132507057627309)) (lf 3211639))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 4362461229) (lf 8855211861385427648542) (lf 4362461229) (lf 4362461229)) (node (lf 9076798002144061571222) (lf 138001057890360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880247)) (node (node (lf 10671480971) (lf 864791194952532022) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719529) (lf 8265060173910305767468) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 5534689829625983565832) (lf 14967038111) (lf 14967038111)) (lf 16175079617)) (node (node (lf 253979) (lf 98966650126366) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1135019264605585484) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 1044917583901933590) (lf 7047274535) (lf 7047274535)) (lf 3457353)) (node (node (lf 127004935774343) (lf 131954281152576) (lf 127004935774343) (lf 127004935774343)) (node (lf 42336231399437) (lf 882790748645785614) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 8560262142076933308496) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1008893184392585246) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 1134993975838146590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034163414) (lf 1130531062973005892) (lf 15034163414) (lf 15034163414)) (lf 16577798361)) (node (node (lf 1220629) (lf 112155823800387) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 9297978763947629002798) (lf 1564861) (lf 1564861)) (node (lf 15101272273) (lf 882780298453483528) (lf 15101272273) (lf 15101272273)) (lf 3522835)) (node (node (lf 10551960982613777399822) (lf 1376340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 698136016694919176) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 9076734923155465437220) (lf 15638257833) (lf 15638257833)) (lf 3440987)) (node (node (lf 128104447385737) (lf 138552827412566) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 972862741596012564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211053) (lf 11544059948))) (node (node (node (lf 92368171745412) (lf 783720904101576748) (lf 92368171745412) (lf 92368171745412)) (node (lf 9002857884217955877012) (lf 1135006073419169844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 130852286480454) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 5838725143) (lf 138549404860500) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 9298077846437966217268) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 8560262102494514708488) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 319523) (lf 139649520484396) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 972862740790706184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478797) (lf 8560226100085774745656) (lf 68726792478797) (lf 68726792478797)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 963862689703706652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 1130531059885998102) (lf 62128917192781) (lf 62128917192781)) (lf 1990771) (lf 13690830915)))) (node (node (node (node (lf 1335431) (lf 878288799225069596) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 1134992876326518812) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 1130504672680280102) (lf 1761367) (lf 1761367)) (lf 139104664461493)) (node (node (lf 112710479093893) (lf 864790088998453300) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 9297969755648862617644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353181) (lf 1130533264412213352) (lf 16980353181) (lf 16980353181)) (lf 2089185)) (node (node (lf 3825393673) (lf 100066027552796) (lf 3825393673) (lf 3825393673)) (node (lf 4362592311) (lf 1080969471202066496) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 972858889278636052) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 8412526040113757855906) (lf 105565330604086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047159817) (lf 137998105100300) (lf 7047159817) (lf 7047159817)) (node (lf 139104127393965) (lf 972891874627551302) (lf 139104127393965) (lf 139104127393965)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1135014318951071772) (lf 10000343173) (lf 10000343173)) (node (lf 167130062766124) (lf 7527082316872943042590) (lf 167130062766124) (lf 167130062766124)) (node (lf 1777753) (lf 1062950677531951160) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 11745222791) (lf 107214598209590) (lf 11745222791) (lf 11745222791)) (node (lf 12953526453) (lf 1144008871808499756) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 1269907) (lf 10603888670) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 9371909871923351961676) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 8560262110191096102934) (lf 7986798663) (lf 7986798663)) (lf 3342667)) (node (node (lf 6715398561535624495238) (lf 117661435084876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 1130522263255973902) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 8707908152260916215888) (lf 132507192058031) (lf 132507192058031)) (lf 1597475))) (node (node (node (lf 4764917767) (lf 1144001175226966046) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 9372080983420424912926) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 1098986071620747332) (lf 778315) (lf 778315)) (lf 2007225)) (node (node (lf 5704491029) (lf 1008918479804039244) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 9298023799943902789678) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 8707745983091911983112) (lf 827459) (lf 827459)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 16912810108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 936839987327451174) (lf 16175145129) (lf 16175145129)) (lf 3408225)) (node (node (lf 1044928033423917192) (lf 139653010145376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845521) (lf 1062934734143586324) (lf 16040845521) (lf 16040845521)) (lf 7584161873) (lf 11677491246))) (node (node (node (lf 5033271307) (lf 918828887084204067) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508519) (lf 1135007172930797622) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 135250333057094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347516)) (node (node (lf 100615985488019) (lf 1080981571400237142) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 7896125297933001785398) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 9076770936559321677832) (lf 1990851) (lf 1990851)) (lf 3260711)) (node (node (lf 1368227) (lf 112161863598126) (lf 1368227) (lf 1368227)) (node (lf 4765294601) (lf 1130531058946473992) (lf 4765294601) (lf 4765294601)) (node (lf 68726792429613) (lf 1044942872669372484) (lf 68726792429613) (lf 68726792429613)) (lf 3309933)) (node (node (lf 7315234853) (lf 7527046286976412385308) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353741) (lf 1107970730551590934) (lf 132506252353741) (lf 132506252353741)) (lf 16577880275) (lf 1597524)))) (node (node (node (node (lf 1597579) (lf 810733699330375708) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 819747501761806366) (lf 105015105872015) (lf 105015105872015)) (node (lf 65427317907527) (lf 936839992360697894) (lf 65427317907527) (lf 65427317907527)) (lf 69826975260727)) (node (node (lf 918820095354028164) (lf 963869287243235380) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558581) (lf 7896026213243641315372) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 1108013062084804712) (lf 8523604055) (lf 8523604055)) (lf 2072817)) (node (node (lf 5972860937) (lf 117658213859356) (lf 5972860937) (lf 5972860937)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 828744799506333718) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 1130531059214909452) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368015970476) (lf 1107999865461932102) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 864777995511398430) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 107756837699611) (lf 6510288983) (lf 6510288983)) (lf 140204310323383)) (node (node (lf 82814444134824463330082835) (lf 1135014320695902262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516157) (lf 7527082325669036064814) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 7674584199774221926408) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 138549069316126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575929) (lf 1135024762163740756) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 882795691616272420) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 101716168335525) (lf 139651667968076) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323589) (lf 1130485979774369812) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 8707908156658962727000) (lf 16040943791) (lf 16040943791)) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 105564391891008) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 963864889532268588) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 118753161953307) (lf 1810635) (lf 1810635)) (lf 1908921)) (node (node (lf 99516339626117) (lf 117658683621460) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 1080959575597416494) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 972852292208869384) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 15101075613) (lf 100067101294636) (lf 15101075613) (lf 15101075613)) (node (lf 46734412128261) (lf 1130504670667014152) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449960523) (lf 8707800042780114944038) (lf 7449960523) (lf 7449960523)) (lf 3514795)) (node (node (lf 1400875) (lf 756691609286066204) (lf 1400875) (lf 1400875)) (node (lf 122059750981774) (lf 738675561106538518) (lf 122059750981774) (lf 122059750981774)) (lf 132507192107217) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 94563637682220) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 1135019267558703180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (lf 16980549869)) (node (node (lf 118208171532423) (lf 1135030262339436640) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107741) (lf 1080963973643927606) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 9076842994153359736840) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 10773132750418740527108) (lf 131953073193006) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159879) (lf 1130534357481406472) (lf 7047159879) (lf 7047159879)) (node (lf 132507057873069) (lf 1107993268392083524) (lf 132507057873069) (lf 132507057873069)) (lf 3342703)) (node (node (lf 130303739125925) (lf 8855247889082935050268) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933395) (lf 882795697320525860) (lf 5704933395) (lf 5704933395)) (lf 2007157) (lf 15033720928))))) (node (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 9298023790048298139676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158341) (lf 1130522264732368932) (lf 64327135158341) (lf 64327135158341)) (lf 13724904574675183108148)) (node (node (lf 42334217805837) (lf 1144021519279570988) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 6641611587432091074604) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 1130531064315183192) (lf 6241755165) (lf 6241755165)) (lf 115457101795695841518534718)) (node (node (lf 963870386419851410) (lf 1144052852273938499) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 918839882737614912) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 7674521155976508391444) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 95119098552453) (lf 112162266251316) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 698139315498287116) (lf 5436383241) (lf 5436383241)) (node (lf 132507057823917) (lf 9076734940747651481668) (lf 132507057823917) (lf 132507057823917)) (lf 3228021))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 7527046288075924013086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 882806692436803640) (lf 135804250415255) (lf 135804250415255)) (lf 13798700558169410289718)) (node (node (lf 1215997189164187654) (lf 1135006070465912884) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288719541) (lf 9298023798844391161900) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 7231763262812585050120) (lf 17114603743) (lf 17114603743)) (lf 1974497)) (node (node (lf 1261056277933637640) (lf 11275583518) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523341855) (lf 9372081002112122585152) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 7969876227838769135638) (lf 7449944167) (lf 7449944167)) (lf 3227975)) (node (node (lf 127005338443943) (lf 12885590080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 1107970729880502284) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 1062977062656868422) (lf 69826572574767) (lf 69826572574767)) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 918823944785068062) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 729173) (lf 972885282054144068) (lf 729173) (lf 729173)) (lf 2023657)) (node (node (lf 14161207443) (lf 963875884313002048) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 7896026214343152943150) (lf 516123) (lf 516123)) (node (lf 15101305049) (lf 7674674271766769500168) (lf 15101305049) (lf 15101305049)) (lf 3211535)) (node (node (lf 1302559) (lf 12215189558) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9372081028500401651824) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7969930278730879074340) (lf 1908841) (lf 1908841)) (lf 3539287)) (node (node (lf 128104447402121) (lf 17046683732) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 882790749048438804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385) (lf 13087522846))) (node (node (node (lf 92368171745412) (lf 138549740724348) (lf 92368171745412) (lf 92368171745412)) (node (lf 9002857885867424759972) (lf 819754099502661684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 138004279394374) (lf 2056415) (lf 2056415)) (lf 1040507)) (node (node (lf 1237015) (lf 131952334995540) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 7527136372163099492404) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 7969930263337716285448) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 15033958558) (lf 123156845821996) (lf 15033958558) (lf 15033958558)) (node (lf 125357547602052) (lf 936833943771676680) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 972878680487936056) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 15772000427) (lf 819747501627588636) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 137998776188950) (lf 1712209) (lf 1712209)) (lf 16175177937) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130533259848810532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549861)) (node (node (lf 112710479093899) (lf 1144021519413788718) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 810742496564248620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (lf 17114833137)) (node (node (lf 1543675913) (lf 94568469331996) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 9371864829330008408128) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 7969822183543728963604) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 99517413499013) (lf 131953475846196) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159889) (lf 828747552983023628) (lf 7047159889) (lf 7047159889)) (node (lf 139104127590605) (lf 9076770969544670511172) (lf 139104127590605) (lf 139104127590605)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1008892084880957468) (lf 2483200005) (lf 2483200005)) (node (lf 7583686701) (lf 9371720695450234617886) (lf 7583686701) (lf 7583686701)) (node (lf 1108004270019068054) (lf 972878684984377400) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17114783959)) (node (node (lf 11745222795) (lf 864791188510081078) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 8855355984270085161004) (lf 12953526455) (lf 12953526455)) (node (lf 2089183) (lf 6789068426640514777096) (lf 2089183) (lf 2089183)) (lf 1144052859925168320)) (node (node (lf 221203) (lf 100066161770526) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 1144026463994544204) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 7969930271034297679894) (lf 7986864231) (lf 7986864231)) (lf 3162443)) (node (node (lf 100617059360903) (lf 138551351017536) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 85221681184782) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 8707836094666878156880) (lf 16175194347) (lf 16175194347)) (lf 3441023))) (node (node (node (lf 2617368583) (lf 1134996726899245086) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 1144001175227105310) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 1062957274601717828) (lf 778333) (lf 778333)) (lf 16577798329)) (node (node (lf 1946329107) (lf 112163272949836) (lf 1946329107) (lf 1946329107)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 15101272273) (lf 7674728314962298044424) (lf 15101272273) (lf 15101272273)) (lf 3424537)) (node (node (lf 10671546511) (lf 14362673238) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 698139315229851656) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 882796791127900198) (lf 16175145189) (lf 16175145189)) (lf 3539291)) (node (node (lf 128105521160329) (lf 139652339056726) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854107422429315212) (lf 1130522263658627092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211049) (lf 11543273516))) (node (node (node (lf 11275411590) (lf 878297596391964716) (lf 11275411590) (lf 11275411590)) (node (lf 9002857885867424645268) (lf 1144013272673927220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 138004682096710) (lf 1728667) (lf 1728667)) (lf 2056427)) (node (node (lf 5838921751) (lf 138551552344148) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 9371864822732938641460) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 8707836055084459556872) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 352291) (lf 98967723868206) (lf 352291) (lf 352291)) (node (lf 5436399685) (lf 972852294557827080) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930637) (lf 9076770962947600744504) (lf 68727060930637) (lf 68727060930637)) (lf 3342697)) (node (node (lf 1417261) (lf 1144006674798854172) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 1062934734277804054) (lf 7584096337) (lf 7584096337)) (lf 7986913395) (lf 13691805772)))) (node (node (node (node (lf 1597575) (lf 878296495806578716) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 774711505488019486) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 882796796832153638) (lf 65426915254343) (lf 65426915254343)) (lf 1135041812513980596)) (node (node (lf 112711552835717) (lf 918833285130780707) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 9371756731943835041836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1071984265065775208) (lf 6510338135) (lf 6510338135)) (lf 2089153)) (node (node (lf 5972877321) (lf 105563585773596) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 1135012667535818816) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 7969930269934786052116) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 8412490009117514285188) (lf 112162400469046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101460473105837752328) (lf 936833944040112140) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 9298240007368016167116) (lf 1044949469739221062) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1144003926019784732) (lf 11074084997) (lf 11074084997)) (node (lf 1369155863667130412) (lf 7527091324072197799966) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 53332287348821) (lf 1071957876786708536) (lf 53332287348821) (lf 53332287348821)) (lf 16577650871)) (node (node (lf 11745353871) (lf 1080971125167358006) (lf 11745353871) (lf 11745353871)) (node (lf 12416622761) (lf 8855401020266358947884) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517712) (lf 675614715594063880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3416479)) (node (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 9076843001849941131286) (lf 7986798631) (lf 7986798631)) (lf 3391821)) (node (node (lf 8486285992611741450374) (lf 123158993305676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 1044920335231418382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 9003056057440805912656) (lf 17114734831) (lf 17114734831)) (lf 13086916643))) (node (node (node (lf 4765048839) (lf 94569275613228) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 783720904437121068) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 1130537660042870852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580633)) (node (node (lf 5704687637) (lf 1080976073842098252) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 918829987132964910) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 8781532959386884407304) (lf 843843) (lf 843843)) (lf 3490077)) (node (node (lf 12953313437) (lf 17047027838) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 747682759421771784) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 972868784883286054) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440993)) (node (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040730767) (lf 1071941933398343700) (lf 16040730767) (lf 16040730767)) (lf 13577312605488510992464) (lf 13087653934))) (node (node (node (lf 2885804043) (lf 918828892922937388) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508503) (lf 1144014372185554998) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 138005219033158) (lf 1810525) (lf 1810525)) (lf 14020088513050675216444)) (node (node (lf 118208171532435) (lf 1135024764781297750) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 8855355989767643299894) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 1400995) (lf 11677630510) (lf 1400995) (lf 1400995)) (node (lf 5973352519) (lf 1062934733338279944) (lf 5973352519) (lf 5973352519)) (node (lf 68726792233005) (lf 1062957271447289924) (lf 68726792233005) (lf 68726792233005)) (lf 3162479)) (node (node (lf 7315234829) (lf 7084333436405832597532) (lf 7315234829) (lf 7315234829)) (node (lf 131956429430988) (lf 747687708499165220) (lf 131956429430988) (lf 131956429430988)) (lf 16577880243) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 918826693564137502) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (lf 69826975162455)) (node (node (lf 918828891447050372) (lf 1008905283517022260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 1130538761970434152) (lf 6376054815) (lf 6376054815)) (lf 2072801)) (node (node (lf 5973155861) (lf 123155772080156) (lf 5973155861) (lf 5973155861)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 7674674279463350894614) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 131953610063926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328511995280900106) (lf 1062934733606715404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298226494919463764140) (lf 1044953867785797702) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 810737553727979550) (lf 13221601413) (lf 13221601413)) (node (lf 92487031301390908245950482) (lf 8855301933377975222302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288983) (lf 107762541969476) (lf 6510288983) (lf 6510288983)) (lf 140204310192311)) (node (node (lf 10134659219) (lf 1144014369366499382) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 810743596075876398) (lf 499763) (lf 499763)) (node (lf 1585320401457315920) (lf 7969732104954111623176) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 139648580960286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 1144031961552699476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 7674728330355460833316) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 92919941079177) (lf 14362001492) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 738675560972320788) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 9076843038133824847960) (lf 17114718439) (lf 17114718439)) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 107215269986368) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 1080958479844114476) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 118757658394694) (lf 2056413) (lf 2056413)) (lf 1777849)) (node (node (lf 85771907383428) (lf 117653516222531) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466539) (lf 1135002771931168814) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1044909887320539144) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 12886196380) (lf 105564659515436) (lf 12886196380) (lf 12886196380)) (node (lf 97926681115943859833552900) (lf 882790748243132424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 882806686732550200) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 130855844003982) (lf 1130493676490096662) (lf 130855844003982) (lf 130855844003982)) (lf 16175194345) (lf 12214362166))) (node (node (node (lf 11476787339) (lf 107213927120940) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 117659019165780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1130531063778312272) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 118209782210711) (lf 1135030259721961539) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 1135007169977679926) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 8707800028486463782924) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 10773348927599370608674) (lf 138550143057966) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5973270537) (lf 1130537656016338952) (lf 5973270537) (lf 5973270537)) (node (lf 139104127639757) (lf 7969930296323065118788) (lf 139104127639757) (lf 139104127639757)) (lf 3457393)) (node (node (lf 130304812884133) (lf 7527091322972686172188) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 1130511269615927332) (lf 16309215443) (lf 16309215443)) (lf 68727329415253) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p26872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b561d083cc9da701640344dc18abe370270ac175051a3852768c46b08653b3e2588ecb87420f6a141c17505053a863aa873d8f3e1cf274cc3a50b2d031e7298475018e10120ddc06302ea0a340dd4e45815e008a218c16d0861390629681f8997b32f41f183811a850a0e2a182829a9b170c7204d4980963a82394c4991c890f8e6a48d4306960f8c0248e99197a016c02e8d1b1a7214e47658d3b0cc2193c32c8d471a9a352c20c827b0e513b2e74c8cbd1d9e3b2c6a34ecf87c63a6465e805d1a72016c68d82731a8614e4024834b1a92193432b8d4d1a96107c394c5ef0c4e1ca43c84ecb87c6016c08c8d1a9d3f0cec0af47718f321dc21f1cd431a920f8c3308eca87c7350c7678d4706e234fc6a4837f197a34ec1f18d3900ae14e47688d4d082e09d473686f90e261e4c31385ef1d3d3b463238d4887c700e40e3806c87bf0f7c23283e29d9f196c6a44ecd8a1210343034ecb9a8e0dfc1b88cbd1a7e073c01c806c8e531dec394836c9d9307dc28283b51d4d3b1e37782389d8b16b437c87130ef93b0e01c80689d8312bc6f2470d8f561c341654ebf8aa613e20fcc16d03f13af6287855f0bb2166a75dc27303413ae601a80689d4314dc73685ef0c4e3a8437c4eb78c6e0a5275ac637085d3ace01a80669d6311ac23284288dfb00cc03346ef8dfa1bba757c03300d13ab623584289d470d4401f8ea29d570acc0af4ea987420f82736c16d1cd93a9e2ac85789d4b05040af4ea3878a0d92145c14100760272143c28705160baa74cce991a913a8638987928ec71e643b184da837305d40dc478b8c4e1e0c3cb878a9d33196c6a381211d310d9e28983669d3f19446a54e9d82da012c736c5371cd93a6e2af859a85070a0c0dc436786a20d9a74cc65d1a753a5e36986dc9d2b07ac175436780860d9a0d0c16d0a72068271dc53d1c7507e6108819e80a707e469c8d1b1a8634ec13980530df21c4c3c986491a9a107c2f78626852f0a5c37c4761800e005c3b04e9389de1712748c14101bd10c6109819e885f10bc23184308f3b14743ce4e8f86a21d823b7c03b028239d214bc7130ede152214ac29505ae0a5a746c0331cf139460b58e5080a705b4029478f8de61b263c786c89d17002c003810280a714b402981a084df073c037426b84de0b3c1354e89825a199c24c83270d0637240a545a1895210a2085c4ad0859041e0858013020d16761d083dc89bf168426f859c9d0f0f8c1ed808101713a16290819a9d0701ec04d4e81865e0a3a73fc0bf020936c626e84df0b8935566d88dad0b9236ba0fcc52b0a5a35520c0c16b005607e40c04e7d817e038a73dc07b017139e603d809e9cef05d40ddc54303751e561958e088e230b2c38f87108e1309fc3d787950e1139d603d809c9ce704dc098809c8f0b1e643c24e7182ee07940114e6f8d121712736c275034139ae00a84f89cd31bac3c4c77b0f11399e12082ea9ccb010c06f4e6382ea150427c4e6180b2393a380c78f0e011bf63cb86fc9cbf0e4c1bc8b649873078c1104bdb987209445ed4e5d881e1e8439fc7950e7d396e2e180b907b91e761a8803906cd1ade3ce86b70eaa12ea72cc46108e60f2272bc16b030119d633286749cab016c03446738cca19ca729c66d0be211d2728c2510a0200bc0c14e4f83c601fc05c40a3817e037a050c0a10012028a6efc2c9057a377a726c12d063e03ac0a54e4b85f615dc33c4e498eb61d7438d4e4788f2110c25b40e5884a1ae436f40e1825612ec205813c80e3038400580e480df01c4003806e8777010c1b1407d80fa0eec04f4e45897a1a14721c7a90ea51b3e3ca86ce9c830cdc3454e3f8a260d8271ec5150382155a71dc175050207140dc421780fe085c05c4e3982ce123c0af4e3784920baa71ac241052138ce02180e29c631aa40b34e1f8262387a345c66b0d151c2e3bd870a9c5f0d441b34e2d86a205cc02280229c57078c1014e298ed61dde3cb87769c4f1b9c3b64e258a4201141b247238ea21c8a711c14f0206006405c46e78f321b9a710c0c105d5020e09b80829c3f11d416a81449c3b122c1d083f1079138360c380228db7383436d4e1b8b46089a360c6db0d821d4c25e4e198a36166a70bc66b037615042a1868a9c2b150c0dc4e1382ea06ea708c0bf0205383e05b82269c1b1eac3a94e0b816e38260f182269c0f1d1425e46c58f1e1b123b9c78f0ee538163a987418f561d02701c6d30ea91d166e787548e871d743a246b98d721d0a700c491079d37fe1808df08e0b1c143ca86d49bfb1c143ca87a09bf7078c1114df98d7a1e923bfc0850ad637c235dc6bb0efd378617c8de09bef1ea43cd4df585be08aa6f9c17702f20baa6f8c1e3041137be334830f0b2a19fa6e9c6651ba537b66eb833e9bd71c5c369c79f0da537a60c28de7860e080a6f2c35306aa11d26f1c3fb084937862448ddf8ae219e26eec2411bb7078c18382ea9bb304ac244813c9baf373c38b4dd587f211d26e9c4890ced1d8628e83668e3b1e5c37746bf8d7e1c72359c6b30ec2136a6e8c0bf0045373e3cf879c9b9b1c546e5c7ab0db537263d886e18eba1b823d4c7ab0f51371e18382049b8b136c3b587970ec11b5e3d487ab0e291af635e86d6898304ac23f82f1027912fe096849b0632052a227c4c1089e12fa6e1c56905ca11d26e0c3a507b5) (q (ReplayFast.packedGroup 6 0x2e4c7cb837317353e5e230847306a20f3c0fa88791f2a2e441d78b9705a63e5a7cac1f506a20b4c23083b50766310c7ca8c4b1f2f1784441856f110a194433f4f9583ea17442f188829f27138c7c981f70fa13e4e09a81311712065c0de81bf171e2d2c08d80df170d3e465d18b9f05a60b94104813505b604dc5c68223042621b40fa8b891c5a2e44437c373172521b609a813710de21b40114f8f83ea2e227c6c137026a38b45c88037071a2d2a12fc0ed0291065612f81949f17021c09f45858af6161427c4f89888625da7c3c47d1bda19e27c2c66f0aca11d27c1c17702ea08827c0c47f1e413dfe07b80fd00453df624c8667025611fc3814f7b83d2089a7bcc35106a60f1a30ac60d0c2a13e2590c49709322c827bbc6db089d3dd628e8e8f1c5e3dce04a814488cb11ac232842c9ee305347b7c6db09753db63d48dcb064e3d4c0a685a3014a0f927b5c4a91da20f92744c61901ce3a22754c3f31d513da61d083ce9ecf360467483751b2d3a6e2ee8e9a9ecb0fec21d8412845312a41f2422584520b641124f278c5e352a3a4c47b1e4e1d227b1c589078d3d860d182949ebf18641484f5d83463d6e69c82229eb310040654f5780c206d27a1cf430f413d562d38f53864e12843424f51874e020a7a7c51b032d3cb60668f2c9d2713a47494f4d890a19e27a5c0a51c353d2628f851b0cfd3d1e24287489e8b18046fe4f438e7e104a7a0c1af1d0115f62c3857d09f13cfe18d86829e7b0bdc3008676884b1ce42124f3b8b4e1a1279cc24104d13cde28c8e2e9e6b06a414747138e260eda6fec2f71bfa19da799c7a90d093cc6101851b03313cbe0c282669e5b17f41344f2b80c2008a794c56f0ce53c9e3d2873b096d3c966e4814c9e4702142b582089e43034c09e4dfd9bfa096278fc26d1e3b0b7c10247a386b210e46c747438c421a0a39cc7430f611c4e38987a487731e8c39c83b89e37080c78cc1e70b2d3c5e073861905253c560d182209e2714540ca4f118a1a00aa787c515006e065a6e8c05f1ba13c3678382ea9dcb018477247518a421d423c0c0610f0105f6128817c8be717cc1264f0b80c60a040dc4f098a0200aa783c56703d93c1602584309e0714840228e2e9e03133c2264eff8a261d42747c0431d1d1d4601f87509ddb070477644318a6610c277ec2530a16060a77dc241052500ae01581f31cad3be602e8eb89def090419782929deb11642164ef3860e37c2778c515032d3bbe01b80689ddb14f428a81b9036e06643ce81969dd714840cc4ee9845a25e21e8c521032d0f2e1e5845d07a13b9e69d83a108b20f6a772c21f1dc715047094781843e1e022fbc3310525100e32184030bee032a770c4bb0e061d5276fc543036d3b760f584f89db711a423983dc9db308542d64ec98962055275dc4b502cd3a8e25a81629d0b0e841e34e4b86660baa720c4b502c138fe21f8e3a9c7b1b4c2604e3b888a26fa712c13902d11b1e36380a69c4712c419881549c2f071c037478f84221e3a6f0c1d300dd377e076836c9b87090c0654d49838e34f602e806a9a770e841e447ab8a323b523cfc4b302a90e8e1d180828f3330046018474809f013c720464d8aa6193432b85fb09f11e5e231846b07b91e462898e2e8f1f029c3c7816c8f0315040db477b8ef635141b78d408ef70e0c1bb8d3c8ecf11643b34769894a16723b3c45d07b9038623f80e0818f3794063476580be388a3aec1751c2d1d6e3378dc28ea30d4469d474f84ea35223a6c5cd1d911d2e02b8eba8e931994725467b88fa377a09ec12b02790536096814c86bf199433d417f82d605fa0bec16b02f9060e0b58182827f04ac09f413b825604ea0cfc34906bd052e096814a829304b40a4416d82da067a343c6670d0d1a0e33386828e3f19946f046778cca19da1b6c34b06d919e633286788d0b199c34240bd8e3e02f2371c71f0dc51b6638f86d88e771d743ad47138eba1cea365c7130d951ac63a886b08d6b1d4435a472b8ea21caa39cc7810e711cb63c0872c8e071e7c38142cb8f3e0b2a39bc79f0e6d1c3e3d5870e8e0f1eac383423f8ef608fa39ac77b0f2107863cc81e08d9b1e5c36640058f2e001226dc76909b51cce3b384da8e631d9426d44578e9e115a397c74d08ad1c3e3a484568e071d2c22b439f8e6a0e7a37dc731073d1b36397839e8d631ccc1cf42cb8e1e0b2a11fc703047d078637d81e0817b1b3405e40058d62001235ac6b50009068602b81a09c2b05cc74241818a0e06021ddc351077537be1a88e3e9bbb14f471e421780c2085a065c135019517ee33685fa83db05dc0f641b782ea06da0a2c1310289066e0b9819a833305cc0cc419582e606520cbc173032d06d60ba81b486c70d441b145698cde15a2126c179049910161aa840482ab04cc0aa467f8cd219fa6e9c2fd1ba50d961a8836486c30d441b04d4d80c638526a5c4af1a99351e0318e3a9a870d447124d3f892237ba69dc3bf06c934e616f82d9052108362f78606840f081c168820c9a3716e42f54d0b838601ba1f1c55f0b2d014e1f18d4300a60df46a340538cbe014a65ec5191d451e761978ddc80a734e40ce8d43197a0f8c69d83731a7e00e40298d0b0222395468d4053997a1e746a583e31dae014a69cc3e31a8632f469c805d06e63b0c69f46f98e261be276bc0351ca9) (ReplayFast.packedGroup 6 0x17862f08c590722317a2f0c37b06fe31e2141c3ab1bdd065602581f7005a0b4c172820908e604d42308137032a0a0c3308e2d0082062c0e583cf0bc2195c1da8c2702362f1a32bc13113ea2a340698bc70cae0e2c5e645e188c211cc1e782d3026219fc2f08a8d13ea2ac4555860101b22f622f0c3b5075e309c62a8bc70bc20954549856f1529198603285338cba0742141c1f705a60b941048940832b00b416982e504120b840ca829b05061d6c0208f130ca209a2141c1c1032a1d6c0164195832a07040e28bf8832b012c29d802d05a60b9410481b7050606542d88ddc85072fe46a38bdd0cc2045c6024195801e0b4c17080410a2a3c4c73181950c1609a20cac2e108de0a0c0ca85fa846f2e94136840d04ae2a3a025c2e50096083c01682d3041208dc01285330b9a1bb45a58039006e2e444408b890a0a08e472b86e70dfd1bb62e681f704721bfc3b886e70e9a06042a8c551008a00e45a9455196be00dc5fe453388e611845d18b7b03ee00e41e7877518a508de17282db0096088c107802d004a14cc44082370a0e395c3748701047217442e68c9718da0dfc32d8c8c8a670b9416d804b044600b4169820908e604d423081371c5a0f3c0208137026a38b410781330a6617342a881f704721bfc3b8874d178e043c08d8be3184e0a04745455197220dd45c945339746314c0fb83b514b607041c68c96846f22045c48c110b9a08e437f87710e9a2ff40218bbf026a04cc08d810f17f22f741408102809700b416982e5041214cc44086ed0b9a08dc2a88b530dde012c5fb46ef8a6608dc2a88b5305a60b94104802d110225043778e130e4607143ad8bf890db126c7b8475b82362efc0218bfd06ea3002391cb5303b630241408bdd071a043c5fe8043177d1bbe29e8c01070230222a8c55105a60b94104802d0a661bb444085cd03021ba4380823b08e611a41ed833b0bdb04c409984d302c9154611b82d305ca082401685330dda2204230846908e611bc3ad802517122d2c2838e570dca1c7437785511e0a2e322a8c5590b9a2e2428380251cae1b940b5800d001e0b4c1708723173614f40e28e13171e21b45c8834910e21acc2f684f90a2215445d2826704a62a4a438c531172521b65c78b8902d6003400782d305c2010c2898b8704ca13e412885ed10e22a1c359852f0b562e9c31c8a968e470e045c946ef85a60b94104813702663e3c52b423785a60b94104802d0a661bb444086ef1712141c2e68025026204cc72b86e90e020ec45c282151d3e08da377c46108e600b401c83cf05a60b9410485330dda1734440813702661bbc0c086e90ee61c043a6872301722eb2391c21504711bbe01c813702662ff41da8a89042a02e45d446ed910230444a08507174611cc23081810dda1c8c377803900862dec5eb886d079a320c445c3b312c121b609a81310266046c08e810f186e32345f884cf02060ab40b146ef97460094239813108c20f3c62983b513ea067c3778b7b006a03545eb46ef86ea31b2299c02d05a60b941048473026a04c423081371c5a01041e7853318a62e8c5eb83b503ee27d452d818b01a62a32299c46108e604dc09a8e2d079e00b401b82d305ca08242ac85cd0a661bbc5a5886d171a06dc29e888a8eeb0ed44b046ef83ee2502299c5cd008200dc09b81351c5a00940c58ca103ee1dd45af8bc71786305c025c2130a66012c11c86ef02d92f0e09b81351c5a06f408d8c268eeb07dc09883b50a0a1d3454489f5151a1dd41098723033e03645e18b4f03820e345e84ca18b9a156401b8b4b10da2e340e0888b9f1a2e6a436c2130a66012c762816c805b0b4c1728209026a04dc0168f9502e605ec7168f9900463e7444581f71f262e445c98f9110d9222e2308473079e0b9409882db173e32846278c691f36088c61282131116021c40c4f9b837e3e6a7cec2d305ca08247ca8137026a05cc3e880229f2b00b416982e5041204d416d81371f2a088c0ba802311021f427cac3b108e611a41f24f8f842a02e45c2488191023e3c5cf488183e607dc60643b1826e04cc05c402d85a60b941048473026a0b6c23081371f2a00b444082211f3a38b47cc83cf07622e445c9837310db0dd45cd81cd16950ec60fb83b110d93e7616d82d305ca08247ca8881044200b4239813508c204dc7cf81f71f3a21b40118351079e0ec61d883b5182e08445d64f9f971a2e145c4821103ea21b27cec2d305ca082401681f70f993e6609a81371f31220601682d305ca0824239846107ae0f341eb8135026e22040fb83b1075e0d4401184e506c922061eb8135026e04cc5cb85d31f3e2e240fa83b1075e0d440118f9d11013e7e1eb8135026e04cc0b98e2d00460ebc46b8f9d8b7202e27ccc19702e6138c011487786320cfa1d8c135026e21dc43c8022875f0ec41d983af17210ec65cb83b5188500b616982e5041204d409b802d00462e7c0b98c0d03f307cc3e6402d85a60b941048f95184a2e7c239846106a20f3c6278c69005a14e402b8f99181a07cc28688791cae0ec43728c810e3a07e41eb8bba9f3331a41a88c4f09c6065c7cc8c93039a3e6e1ba8b769f3331a41a88f9786e6313a7cac135026e05d4011835109c63e545cf8c4f1f2e30340cb81bf03822ddc1c68c929f2f07cc3e84f9588c211cc1a883cf1f2607d443c8f951722))) (q (q (ReplayFast.packedGroup 6 0x10ac4bc472181a214e45a5807300921e3a37fc62f08511bbe218853387ae2dea140c4d307b903460688131026607e62698160832b07e40ca83730712317a0fccc3f18960df46234195832a3192016c519007200b20cac3711909034606881f9032a1bbc1408c7d038e14ca140c0d103f205d414086ef18860dcc62c46ef81a207e40ba82810dde071c37f8c4b06de319237fc379070a30fa377c1f9032a14ce3c08eda84771b9c3b6854883f30b9416d813702663b6c0fc8223017107e676d81f905a60b942998203047604dc09980b90dfe16e44b486ef0baa319237fc47308d211842378b9303e61e621d8cbb704223082140c135026e0d4401c802283f311cc23483dd07620b4c1728533040608ec0688281032a1bbc0fc837906de312a0fcc135026e00e401181f9026e04cc60485d5017216e440146ef800a0b4c17285330406034475e8e5900723cda140c37917360ddc14046e98a3200e41b243b19db613c416982e50a66080c00284e308e611841a883c90b360b6c1d886098b72088a299c47308d20f7411d8137026a38b42398461079203440028137026a05cc01b802309e2146c239846902661fbc05c83db0b72165c40383ed0d3e200211dcc59183a034409a8137026608ec05c820f0a6605cc71680371886008c3e581cd06e631f2299c53900ae2e5c06882e5026a0b4c09b820300a607cc3e687d102da008c37880390dce3c44621423b983a2e5c06882e5026a0b4c16d813704422ecc10887d70fa6008c01b82030506014a0bdc25314b10346068817b16ce08ec377417b826a04dc37f8b6302f62d4c716836f16bd05ee068847308d20f6c16982e502f6080c002823b01a21ba4287855f0bb214ec75e85991cb2182429985568dff08ec06886ef8dd2196c2f046ed8b460f6a304c35105c211bc3048e628dd32dcc63e837b18c91966098813302c5193e28782e108de157c27c86590c9e17ea304c6090c8e17ea141c1f312b1034611d80d118ca08ec0688b7305060dd4625428385060012366c6ab02c10ebe1d786c512be08bc4d646c5845a08c44b443af92b225f4119897281a3001406886c5075d034628780d0875f2d7c1d78b628d8b196c361c6c306fe0dd462346c3987e0e2c62f466196e6195e625837518c915463fd84370fe9141e1eb8220875f0dc432d8b6c84770014172813505a604dc11d83af0a0a38b4101816a8a0b067c11b43af8a0a2d9c1bc8b62847704d409b83af047638b4283838d0726310a283cb67070a2d7a11dc3af026204cc2828b4b16f62d4c5b385cf03e63c241c786e916da1c0411d833b09a2058a282c393070231621d7c005075e0e341c083fd850630fa1d7c00516c60dcc5af82838a32034211bcb5f06e62d8a0cfc38d070230fa0b5c51902d50656239846907b505ae1de8e9a8253157c73140d1877a0d82067c1350262037a044c519005b0ef41b240258bb2157c3268556800b00b416982e5041200140128c4f01122ddc01b888118d200d401b80cf177603441b78c8081a30b9416d83b107ae088c5ea8c0d05a60b841b98c9304de071c61a826504a22962067cc69019e0dc42058c88819f029476d408b88163202044c005005a0094025cc4f06ea31a2012c03900862ddc5ea811d1912043c5f78131026631a41bd811b19023a2c61a84cf055e058a002c02d05a60b94104804b032a033c0458461007200d423983cf046e07dc00283b5155600945e683711791009609880d513e9001601c803503ee00942a88c47178e00141d7844715550016283816b03ee30fc015834b0dca1ba436283d7175a01cc028808912c60344002408b819e0b4c1728209005a065411b8b6d16c6022c1da8b5f05060df45b9408b832a012c01682d305ca082411b80cf02522d8c5b681f7004a0dc42a881810dd21b143308073011504a60fb82d305ca082423984610251033e16982e5041200b40ca823703ee11cc2308657019e04a61e6888b16cd033e0ca82d305ca0824016804b0cae2d2421a823703ee009423981290262118409983e7019e0d5c1a48505076a0f3c43a89f5144e133c1eb8aad169a126c23f84b900e61d4c04586c30d8a1c845b1819f0dda00141fe870f0ab61b32067c2d305ca0824016804b032a195c11b81f7004a15445af816b008606045b1834b0dda0f5c5a68073019d1bb6028866187ae2d32067c0cf169d195e11b847308c200e41e78657081704c4099840a8caf00e40fb83af12c1102e2678160846f2d2c01c8037006a2e44440886f173619445c38b8917220b4c1708236832b06545c9819507022e6c1bf82818cb62e620cac04b005a0b4c1728209032a102c140865707020f5c5db4657809a0d2c0fb802500e60e041ba8c4b008a010c6048bd102d60604067c6e50dd2001436280cf01110a060fb8c650ba2195c37886ff0472083c330804317920f5c5d7804f1832043c08d85411c262f941408c2a8cc311cc23083cf0eea30fa32bc473026a11a4230846f026e1b9c0c087991c5a0e3461f440b8cc2102c32b466188e611841e6819503ee0b4c172820912c20ecc1c08c7c88170ecc62c4195832a00b4328840b06ea0dfc32d8c4700862f3408d865d185d102e16981f705ca082432d8c7102f60b4c1708c5f071630fc021826d1792095c2058a8e8caf07dc16982e5041211cc23083cd12c1) (ReplayFast.packedGroup 6 0x350c65e82029457134c1fb4a17842a3d4a445c3270d05220617e84890da6373c09e8f2d1ba521c624080d505fa04f2437c1a31d011d0e24e87428f570e841f883e08f3f0d842498f748f3312846e587a9029609dc341478f866a02dc0aa4775893212ea3b8c7ab07911d8612185d28eb7125c23f84ba8e9b03fc71140e581ca052a393c49f01da052a391c43f089d053624d8667097a1ca43a985a31b961e54052814c8e4312ec72186828e0310dc6f1464f865e3c52314ce490979178616f82cf030a08122e9c223044e01ec7954473860e3c74133440b860e0adc0c28f1d1e5d0ec6244813e85b70e841f883cc84df04fc36c87a70cf108de0308e76833f010c79b419587e63b52067c18503b5028619c879e8117010c1b24025826a04dc3274005846e067c0028b6d004a2d9c1bb8b62804b08dc0cf800516da0094050874d16c501ce0398c5f18b20e0c61f407380e6311c1bb8c4280e70dc41b78c78800b08dc04580d105b601741728059044201cc06780050762065401685d306f20e3c62f407388d211bc02d842b026625e4039892a819f022c06880050c521782045c0cf00d2033c002826f011508de205819f08e600140128cbd046d102e380840b011511ce205865b033e2dcc239846900961c0675780d08ddf00c42868e568bc311cc234805907c9067e002819f0dde196c36180890bc11bce00b8e6a8c53005400b850f05ca0b6c2af85d90a7613e42ab86290b8a1bcc1eb81a5044118a6170846f0c5219442fd46f388e611a42e280b507b91bbe00380d1007e1b0c32d819e8caf165c04b859887fb035c06a8912833f00141fe8cbd033e0ff40028cbd0cad193e0b9803d00450ff600280d1000e0ff41c0864f06f631f21fecc6507260e341fe8c588c9f0e041ba8089189517b670386788bbb1d1433c43bd877a350a2e9cc1d04222eca1b3c03d06cd11862d183e487a318fc14c43678a3608040cb426f878639ca067c033000e0342045c47308d2012e02c83dc800b00140258c4f019e2eec02c805f0115033e2308c250096313c002800704de320417282d305b60b8405280cf17de016c5bb8c690702324c77f83670ec22f5465183d1181a082c1368257044208444408a8687a30d9c77f82e505a6174c10483d08ba70b9416982e1039608241348e14819f174c1378c81019e102c6348c8906fa046464981cf1869033e5bb8005000e043c0678bd48ba702942308c2505ca0b6c1108211128511860258c4f000a0174031808b98d22ddc5f783810bda324a025cc6906e23224137808a800b00140258c68814300fc1df8e728097012c649826f190202841df8f9681430b941698131026e0274050803d0409012e002804b16ee118437e404b800a09bc6408eff0095118617282d3026204dc0e680d1040a00cc04d426f84de17745cf83e705ca0b4c10284730262118409b80a1013600fc1e3426f84de174c5bb45ed86ce193a137c5ed0bba2e7c01e82d305c231a41bc836f1926313c0e6851506ce1d840cc826f04d1193e0878bd48bdb17745cf8137007a0f9c2308473026a38b41e38e728bbb17745bb85ed0726324a2f6c5ed189e0f9c2398461010a0f346f745ed8bba0e1c5bb45dd8bba2eec04280590009177605283e71db5174e1bd8c688a6712840a6423589120bf433c41a181e618845fa41819b9a0cfa039c44101da2fa2024c1310266057a012c0d100e62d340308b5700be2d4411a81a10092072c5ad8273169600945bb81f705a60b9410482e105b60a3c4ae404981a201cc5a68061046a0b4c1728025041201245bb8b4b03ee14cc5ab8b5303021b9438e85df0dde2d2c5bb81f708e611845b383cd0ba60ecc55741a181a2001c0398b4d00c208d416982e5004a08245bb8b4b03ee2d8c5ab805f16a204cc50b8ef116a60604372871d01d60682299cb5716f617342994025846a03440398b4d00c22d5c02f82e505b600945bd82230426191c2f64025846a03440398b4d0bba017c5a8806116ae2d8c5ad874b0dee1cac29c804906da10640128b6c8bbb005400b853b0c9d14ce1098ec7086100962878015002e0b84237853b004908d65b18b73046a0de45b3423581a201cc5a6806116ae2d2c11a82130a6508d65a6806116e6177411a81d88bdb2d445ab8b6308d20b6c170846f17020a64219841f047309ec5634235969a17740308b5700922d8c29c816d0de61c043908b770de21b9c7848b530a36001c0988133046a07bc755819a846b2d340308b5700922d8c29c816d0de61c0411c82350baa0cec2f68b668bbb01845ab804916c614e40b686f30e021c845bb80070bba08e42e785d516f60f5c5b3407380e62d8a390c1f70ba208e2364c3ad0e1d17760f7875a82d704c4099816080e701cc5b680a508e604c4234813302c2133c1ee4073814a11cc23483dd01a21c845ab806316a2106421a846908de10ac5a582e505a601cc10a8b7b02d608245bb81f712c905ae17282d30bba1b241be8b730382080c0b546c98a820df43ba407381a21c845ab806316a2106421a846908de10ac5a58073014a012417282db0e4606940d781b3044e1dc42ee80a70d921c9c1b6852b0eeb2dcc28785568ee310645a582e505a604cc1048b7703ee2a740758a2a8eb707cc7a78b5282d705ac3a6c37116bd1c8e068806316a2106421a846908de)) (q (ReplayFast.packedGroup 6 0x3a0404f4bbf82822efa0d9c1b302893f76134804104cd3f6e0088007013d3f6600e800f01351e6619087990da13f5e2508327029514ce19385329d173a2c72a4fd5867e37346504fd3896602dc2e18f109fa307a404783a2992712a46494fcd816e3f327e7c5a3014a08927e6c5b904493f2e07d8f409f93145c2cc419381ba064c1354c5f98be1a120d9cfc501ba036c5ec8f7b044a06cc0114fbd8d123ef27e3c1e91ea13f160bb817504453c967a9832709423c927e1c2650a3e065a7e0c3f30bd51a1e31086869f2b3e543424fbf8482184c3058b669d2b19bc74a4fbd84320a4279ec5bd0b8213e20eec7a91e7a199c18f812d1b961ea42998279014a1c340ee82269cd7099c0208e6a9f7703ec07a80229f7302dc3c78f0700c608827dbc2690147099c02080a284f30c84250888b04f2052a5d4c66d17513ed601d803d04d53c1e11382210a8206e203fc07f1e0d3016249830918093ace75986fd02893ece200847498d30c2406e8c689f6312a478846df8dbe1b3c0924faf82e605e41334ca38bfa03347b248d58662328a469c8d311aa008a7d6c79b0cf1314e25083271b961ea4629451f84ca147c1344fab8c3210ca7d4c3a707c916161d083f307c216bc2c24e15866238525c2c24117093cb624f843b1e593e9e0e981db00ba384a7d2c0c301bd3e8e24885890cfd3e8602f81029f3f12b40aa4f9d8c620a4a7cdcdd71ba53e6636781229f2f184c3058b529f2b1af43d8435f8db20d7a2c2c3f307c216cc27c85850a3a0f1a600c08d1802008a7c9c4b31bc93e466f5833e81cb127c0724f8d89063e327c7c48305e23e3606a813c9f17016402e82209f0f12c46f2425d85be097410246f38de6384a7bac0e70f1d3dce183818f1bc53d3e183818f1d353d362a085c498b318640738c589e9702340414f3d8b463d4a79dc2fd1bb13cd61ff862b0c162f52797c57d0ad315a427c4f2d87f6039262ac327094231547a94f2b86e6336a6e4c3271b913c8e120828e9e43116c0a24c8985fa3222137c2fd091209ba1afc7a706bd3c5e5f48ec89e2b116422e83e49e2717a42ef83de9e230e841f24f0f8ca209aa782ce4f1cf60822778c4a907b53b8e06f82649dbb03341324ed5801202e2079c49f064e1d0c0798c5484b7096c1754ec78f4a1af44384ec5860e063c06e82649d7b090431882909d57016c0844c3f85fa30fa74dc033040537260f182211bf602942d18dc90a653a0600581089cd7028c3c74e5980ba3b8a72bc0b70f29391675c826a9c4700d41354dc99b923d4a70ac0fb1e69383e24e8b4a9c0f078c6404def866a376a5a7c587169d320619a8c809bc7024c1014d478876378a651c63701fe0a4a2dbc4a9066618fc2db4ca1894239321d9c485076619e264bc09909263b52649c797085531f61208c2f0f3a19b463e4c8d862a0a8419f4c899bb2374c5ddc0cd17752f8e259833917c532161798676990718fc34545b78b6e1a2a640c5b91c1d31f6120879d065e19bc5b34b57860e2d5c1324c79830a081a638c3a11e060f3a636c1eb0ad131a60c5826497cb18646a54be397ca2f8c5cb4c658cfa09aa62fcb8d0f651d8616b82df0ec131664458c559b92052a629c88b1e2e052a625c4b10b72312a627c45b08d60f3a625c0b71d51311e0bc8bc8984b0c6c6124c439ea63d2c2994bcd8b862f3261fcdcf0da60c1c2448881076219e461bc2df1e4530d633781e705d530be18381910c26099a615c5a3014a12a47544c278b4617aa612c79b0f4e1e645c64bc381322f0a610c5fd025d2fa60598be8983b06142b585fd08e530662aa818503a5305e24486789823373c33c4c0d816a3912604c1350486376a5fec48905fa2ff409e4bd981622f62602c0dd1ee530060e9805d03b52ff66fc8dd297f3063c73a4bf780c606da5fac0db01ba008a5f8c30705be096c1014bef880a11d25f4c0ad00452f960dd875d00c202825f1cee50eba018c0aa4bdd85be0b441334bd98156008a5ebc35307c92f5612285fa97a3099c1348041032d2f3619b8e0a8ad30e942b44bc98486008a5e3c3071bb637cc12284f89787124c0a24bbf86ce09b25ddc5fd04d92e4e31e8b92976f06940588224975f088c5d78226976737cc76e82ea975f01840dc4bad866e38225d4c24505d52e9e5ab826c974b0bac6f981e709f12e8e1a983da973f018c3ae4b9b830239322fac5f509f12e6603f81ec972f12cc19c868a972718e427c4b918c62352a5c7c3151bd92e3635f833e97130c3404c8208970f0c3404c8df0970b0cc41754b7b81e6127c0a54b778ade3d325b9c18d03b52d9e27c863503620a425adc241025d2d5e16f820a8c6b18b431a84f896a716bc2d984f88bef09042fb4b5189520f825a7c307032216d60f182048b6316c42da84f88e53199c3944b4d85e63e1a3cfc51d0f3d2d2e1928f3a8ee30e843b84701892e1c0212fc49f04bd05f617a8f20825f0c1c797402f805e05f205ec12f017908fe0b8823e83c305bc0f0439f869a0e7a358c34d0d611bee1a686fa950f0be4543488b8942222a3a1c3210e851eae25287aa87630bf41d842db89160b6a2d6c4811e7914c62e68531042a15642d6478f89621e3a045c51d01152d260e68f0e955b011470a4a9d8cd204c4188867f0b1e15fc23a83ff09f12a2623d83ed09792a1e2438f8a94b7) (ReplayFast.packedGroup 6 0x2dcc7728b53048223540da87e9089a423a833c6a9008e410e2dc90389dbf0d1402385b9056e40e25dfc31b0e512ebe16f8241175d2e1617e8aa6836b04cc5c240cb87d21fba023c6a9096a059c35480cb096a011c1f9858d192e05a2023c6a90196011c2f385e9036a02cc05b814f02a6033c76f80ad060e12d40b48b570f96311c5df82070ede09925dfc169029e054c05980ad02660c1c8398c470c8a30d42a28ba2836b053c0a980b3015a02dc0998307096a0adc155864b0caa06d40b4854516ae1f2c6238c351746081c3b78f1e974706440b980b3015a04cc183904317d2419c27c4047829e02cc05684b10d52032c25a8ba3213a17ac8328bbf019e12d40b49065029e02cc0568307213e011c8448c470ca60994850908117e92efe3548307056e19540b4909f008e311c5df820302ee410a023c0dd0126011a850d06119ce35fc1c68daca13f05cc1b3818f20854276354865d0ca21794239818f2111426e178813e95af2b5c6c483751b3d41be0bb8204a0ab2b5c6688b9986e6337256bc381071a35ca2bdc47b08f22c1a1e3c47b08f22b5a065c4b520de0fcc1d086a902d2059c602849309620f1c5d185eb016630140568c47029e054c05b849306120fcc2bd8f37173234ec82a814108da032c5f4817320f2099284ccfb51cf1425e22289a6a0df1aa425a816b02d2059c18480b7015a02cc0a9814f20de155415b86c103b2076c0c58e79212e410c27584f10fd2384c5cc824105d6423e847904f0fa1410e1848bf5188e410a84bc167029e12c422686490ca610cc1aa9088a0df1aa483745698a96153c32885e517a205e416f85689eaf15ac0024edf9eae3b7c77d509588f611e44d95093864e21b2823d047125142466a1836107761474135508f98c242365b88381190d050e0a18de517e91e4682e89a4878f17943c883c6a0df12d4837508b88fa11e458b508982ce02cc8395087888a10fc5884b3d888a10fc59e5073a0e605a2842c96d130208b44d84a0b88fe11ec23c8a0a974f01145d3425d860e0972841c47b08f2233a840c44510c541fe2228934a0fb12643904b5781ba024c0c7804716ae19545d3507b89220f1a5f7c24317dd41e632a826ca0ef12d483ac6a902d12fbe171824517dd41ce83880ad02cd41c61848c4704d2099c0b98bf4a0df059c05b9038a0db124c1e34ba5837610a2360c17320d9052624d86c1029100260048007017121661838ba490af21641168856942b11f423f8479142941b60ba81d0a0d71b4c54350699b2a36b41c08ce69e3f0c1c78f506783f6092a832c51906c118e6199863920051b6e36d814a9edf126c7b7814a9c9719ac1208e4aa0c7053c065506187d2252a5d3c307007e010c5d3504ba09624c2791c05f00c23c8a82fc4b502d141764ba822d12c1416e23e847b1491416623e8c84a07340e44a4505788fa11ec5865055861204c45e4cdf317920baa03ec30903b6062c1f2845d00fa0512829c58d07e6325a828c2a11699413e1168f88a09b373c7a3504b925208b44955049861204c42778b991751411e7a3893ca08b11f423d84791659410e0a2802308b6032a7b8c49b06323dc2820c46b07c940fe1508946a07340e44a1503d85de0bcc4b5503b845a25aa210c497084140e61168940a01f0c8c3934c1785fa1b4c6e783b1182e021480750378b5a270281acdf70cf10a1e10b82869dab016476a8068a0670ac40d18d390c9d40c60318e129e1b00641238f0c9bc7061c6f1502f8032004c05c45f59bca17d423a4bc3861a2f0a343c3210d0d3f9e1978fe6a05b18dc08240d9847a0362815c041040540a619d8166a03f091c80f502781fe1e3a812c2f30cf1408e31583ff08513e9e26e851b1f4d4086219844ca03f0ac4437501d8126051262cc32f03460c9c250886f18b20a42805c1872015406e18782eaa0330ac414850178312074a80ac2030abe146c2cb40d985ea03647f05013866612bc80685bb0d15404639a862484ff0a7c13f500f8ad6081a806c4af09f22e4c2df868aa017025c10150098efe1c5a803c5f908020932802c29d1f713f9619583011fc93f561938fd4a0070924148500183460cbc6e44fff83460cbc6fd4c5f8636317a7fec335016e3e0a7fdc06903a11e8e31087a2849719b412582ea9ff30064005809c9887372c3d48c429bfb180424080d71bf91a1e24e86869fef0bdc5bb4ff59fc237e42d647b385fa1eca5c6c2a31f2205f23d9c7ad0f66086c5c6425987ae3b2206cc0d904b13fce0c38097040d3fc6019809c990713742e2470981de1c22580c31506362c022c4c33319050656248858903293ef62e182229eb70b7c7de4705865e068c15687050dc21ec44458f530c32168c7ad4705855a0c9c250853302960294073864f05be21ba10dc2fd0e0901fe10d807e9fdf068c7e647098642188438487429fdb06bc1104feb850a08827f4c1e31be2081401e851503312eb62e18bac9fcf372c3d48c5305be310a7f2c1e30efe1eb436e8c429fc712240be4fe185ea120c06c813c9e8b122406c8f449fbf1e3c6a68fcc9fb71b4c38b8fb9862a0cfa3bfc2fd09121b4c6e7877e98870c9c6214b7b863e2dea3bfc3b10efe19e2775c1e3066a3ee26ecc0451dd51c163698dcf1bb209546e942598e0a09621afc48905fa0d7c1d84e81807a00ec132409f9fb6)))) (q (q (ReplayFast.packedGroup 6 0x3a5c3a585cf09f60a5a5f9cc3106fa30b23a5c0570e9610c45f94edf946214e4233846d08663c7c7818f011dbd3c7e7818ed89e170e241c78c449dbf3b7c1bc838518813b7e62d837318893b6676c837306fa312276ccc61071231026efcf03188114e629c8a31806e395229cc1cd037e308c0e48c3317da09cc16e82e7006e319c171828f0e963b4c1108bb90422119c0aa8a310dee1cac29c80571bbd3af6337866d02e60d4429084f89d5b14ac2968c1a9d5331ac0168c5a9d2f322c0168c7a976b307c0278bb49cd3319c626837516e938c602e81c300d538a61f6856f0bd9382e70589d70aee26e2705c5730ae226ea6d4c53b0a8207526c9c4090a12181a6bcc4170a6a189a02ac055083e0db26a6c53b0bbe155a68dc2df1fd5340e3ba8d019c923ee267ec5a70e5133ee17d85710bd933e606a8f3b1c06338a67bc0eb1c9a0a7c36f41839cd2060a671c4370eb5330e66183711989335e1f489b899ab04ec70184b8995703ac18f8f6e9953123c0a24ca79e763a5c0a54709847a1c22636c49905e60c6c25e87530eaa1d7c3d48dcf0d7e3cfc33b833f0c3217f414d86628ec3091479e8760813f184404f4c6388fe11e448d4c198b7e12bc1ed4c11889605825fcc5ad0c023d0a5ebc32520f92f461558ebc974f0adc60c4b99866a382a396c2f10e592e1617a8f8096af02bc7e342e58b7a31b2169c2e5000a15ac1698208829b0c9c0a64a9d892a2a722e9cfc50ba529fe25483dc90bf12847b6464d8a9a19322f6c47d0bd909b61848bf5188e09b2379c2f10de5092e09a824a8efb0c5482841ed893207b425d477995ae41a4668838519d91dde17d86768e5b0be45c2472185e63042379cf91027d1b6e23383dc8bcf126424d893e8b5f37e47a3453186321c9a239c0631cfd118e36983b1010a0c1c10482df11010f867a3895e872f12a4215428b851609920c5c4632081054636d84bc8007000c054c4b51c6101f6222894c808f353421440038152000c03e83070bb62e8c2f185df0962011c32f859d0f2e0f7484883530ca619241318bd516a502a6023807d00060c1c2ed8ba30bc6177c25880a9019e16741ee909106a6098c0a88b531e6a1bca054c04700fa000c18385db174616bc2d985e30bbe12c432a864b0b3a1e5c1ee83d917aa0d4c13184f88007011c00185e707bd000e02384b11d5201f40c586530cbe11cc6a181910cb617ac1f380cf1c0e0c1c7d78649086a1a745eb81470d26171c82283e5073211ac5ea81b30a4a02a40018957093212dc3ac872d07c2335466b8397194e13ec2988e290a910f8627f83730a9233846718ca90ed615643bb8ed8815302a41c0838d1af20f8468040a992ae199c24c84b70ea602a46818d9307c308544a140a986ea318c6d4870f080e2532028ccc306e63312001ccfd19f633e46558cd319ee337c10a85ef0a0615641a480510a621de43be87630d96000c054418b831601f402384b107c2033c7548bd7060e42441ef85e71746098c1f2846b0e421bcc0a847219e6a10a431981b28de7110c21e8a7e84c7184c13143e197ae0c1c2f4854b0a9e191c32885e507c22e8c2358bd50365062e32e865500fa011c2588ea90316179c1ec844902a10f665d3836284c7064429141b389f2079c797418b808e0f7a0a8cad7028733445cc8cec80fb011c03e85e70bb60f7a04fc30b0cfd01f683b8143013e15540ed818b16e607642588047096a0c2403e86490ca6113479a874d04c6178c5eb81b307b205447b542638bd6346c2d985af0de507b6799875280fb050c2aa809f03b63c0c03e83a107e641b203ec09f028615543608b7306121a7435484b10266011c349904500fa168c2f185b90b5e0f741a983a716a607b45d4831304c61ca4842426387d21e4203ec09f028615540ed869d0d52011c34985eb0e42098c258807c8e4312c45eb81db0612062c0ec8663036606ec25883e508d610ac1ec83130c320f9c8228721210e413c21e89648e43113c3a987a910be2c84390908490bf42142b4c4991e7d06ce5db83351ef641c20a1d0770ad2027c2f186a9096204cc02383090366194c81c8c81044a1e3c19a8f831ef60b7c1738063028609a20d9c3090962011c2b485e317ae17a4354809f026640e47ef8c81044a1e3c63683351f063dec33181b305be0b9c0318fbf0212050c0058fc28ad31aa425a81690d52027c25880470612217c2a786510bbe2f445eb82450ad121ae16b82cd04cd217e68d903887b33b2403184b117ae04cc1f28471074a0e9c0f68bc8836712c475683e4813f0d1482f82b70d52410c32f864b05560adc35483090962011c5eb8ea907ca11ac22e83a708520f6481c878f066a027c0d98f0a87b3089481c40478d52417c34e804707b23b7c2ed85e3192e411402385df1dbe033c2ed85e3192e41845ab83071746168c34984b510be3e5c844485f90be2efc4354ba382e641ba3d1c307040a2fe410443d9896a059c76f8307008e0f642d785b30bc6176c34984b502a6053c155864b0cbe05a42178c9716ae0d8c5d182e70f4608125d1c4b502d2325c5ab8363029e197c325842f0caa0aac0a980b3015a04cc1838df302863c7c3d1cba30fea1fec3f087ef0f462042824c4950cfd3b7e25a86a902ce1aa425a816902a6011c2dc904906121aa476f807f0bbe12d483386c103b2) (q (ReplayFast.packedGroup 6 0x14241b4882b07ce13141658521080e1edc47588e511e2102447786af08fa0ca425b87530eaa1ea46e78e0f16fa223443f81a31ffe078c2834409868e0d4c1aa86710922180c23a878307aa1acc2d28cf0880f20ac16583f686db33cc430840d06a24154676800119ba20ac1f382cb0c8e33d420f841d1002391c7cc8756800321841a8852108121314679886b11c20d644688001095e3794248849311f20ed4416400190c2101c1ac82cb11e611e447a87b906a24154676850910560f9c66e8b6b16de0d1c47d84990c8e391c67a87530eb214d42f7870f0d7600042ae855b0bad00063b184db0e4a1ac4000836c90d710241a8905519da0d54254886a881321841b8840919c921ae32384288813218420482cb10d510e62a888f3087223925afc3550b4122de46888f50ade23e2435c44911c921861a88cd1199a0df466982cb0c8e336420b844906aa364a37fc4af0dfd0b2e1a8852110c22194435837106fe2d7c16548a3999a0e2466f486b90c221941a8852110d62d8c165486b90c221941a885210d860b2a430c3510a42131441582cb86a60d54165482b86a220ac6688cdd06de339a415c351105620c61bd83871ae520ae1a88d7f0ef70dd46ca44c586a21b0c5b6415189360c7c0a844619046116401080170212040c26488390642053c23b835308c21314222882a88c310d423081ec89931bfc34986970d1a10d44188827106a0fbc15082f31a02113a262c47708b2008400b83550212208c21486ff0c3220e4190907c8987122c7bc43b5806201ce2688351076a13142698072876b0d4426983f485971324261847480630d441658861076a10d44328c4900620e0c1c78d75039e07340e38d5f0ef6353c66186510c8e35ec6be825304ea21ac1f7880090d7228c45b886b04824062661c351059621841da8c4900620e0c1c785551ae900c643283511ae20e246cb81cf039a359402983511ae20e246cb86510c8e366c6ce82530bde00c2624c86506a20ddc1b8837d1b02073c0e38d611aa2015c32886471b0a361c2f78e6d04ea1bd439a8d7890cb31241a88ea6876b21941da838706de0e1466181711995330e43283b506de0e1c00b800f00d233721dac86505960ed46618d9506ea05c46734cc38596005c1a88ec71d5e330c1c6c38d1e553b1e1658021002e003c1a8801d11ca0d6446983cb0ad6233e7638234876b0d4422787550da6373c1da88ce90cb0b2c1a888651afe35c40b88ccf0702196c6c0486586a2219476f8d75072605c46664edf86a2219432d8d7290cb0de41bd835110ca05c466948658cb60dec1a8817119a1218600b800f00da0b2c1a8886110ca3a9e6fc8ccd06ee333a6fcc38306e2336a432c35110ca339c6678cdb06e6330a432c86506de0e1466e8ccb8cb6337a432c35119a233341bc865b19a52186165835110ca21843aa8c49089e0e1c1bd83931ae6196c6ba4c4987163122430c3510da6373c66583b1046a02142b583cb10c1332e1a88c83076a31246b883811afe330e32d8f6698f731ec79d45af8b5e2a1a028c35119860144664865b19950b2e6fc87f482e3005c007806882df05bc0b882ca9bf30f9c4008ded8886113c6efc7550da621c26e2c2ff04820a9c44046ff86aa1bfa13fc23d04fd0ed63698dcf07620ed411a4d938b4223ca652c6d50e7e104264ccc990975132e18d833e898b13142658de4919f0ec411a80850ad60f2c43888ce9933125c3fd4c8385fa0ece3698dcf07660ec263dcdf9046931b62fe80cd17f931261a88391188b0dfc6b84c418abe158c113418389ba139c2cd40318a1600c40c18d9290bb1b0442e4c1f9a26046c6b14b7d85f615c423e867896d3157c641859696c318cc2144ac985fa37b411a4a3198de329420b8c8e8b97172c753404b88e2119c02546db88e21b6a2b6c56d1b8914e629c837b06ea311229ccb6906de2d82022c539008a3c0c51845cf8b9e2d9462d839118c1173e2e78b6906ee2dc22e7c37b06fe31ea29cc539008a173a3a5c74b19322d9229cc045159214e45b24ac9871a0e046ef4aad9cbe2da41c08c5a808b01140374a6598c2321c1bc8e9687eb0fd45328c6106de31ea532c38306e2316a1facc41188a0ddc624421396fa2d6417382dd0446084c5324045955a01140e083f516ca319c1c68dde884f11f46364089884e0222556c04503820fd4556853916e92ab602281c107ea0e042e740898cda19ac2a1828d0c85011660f8ac907ea022415b8aad16c2397c0228b6899330dcc5b04aad87ea022460f837316c9022660f8ac907260e341c082b718b63104022caad008a0b9c16a80888ea30f5c64c40898ea202241044c1f95920adc0e583f516ea307c7344ebd8cbe321a60fcaad18ce011417382d51d7a08240448c1e9d7b319c3a88c1f86f631fa564c3f515920762565c121190d2b262a683f51d7a28c2563c65b085128c632d8520852f0a5c74e474b87020e3462045cf9e0639a229cc3731e062d8227dc4fb0b921522290c52116e231841ba8c488a4314845b0837f188114861b8838b16c90fd60df81c90a7228c41fa8ede887b3c2c624838518f50fd632482e305ba0a3c01b82e70cda119c335846d1d5a10ac76c86430a420d9429f822317e61d2c60d8be718de318413985cf04260e3c5658ac718b60fd421e8ac88e970df41bc8c1f191e) (ReplayFast.packedGroup 6 0x373c23e867905f61f42138c49900aa168c7a98685064a16e441e4171a06a3d4a018c3e700aa0dac2b5858d006205c40ab83d5101a11f4138867887ab0f9c02a836b0ad61634018817102ae1a4c3cd87a907aa221c465822d1896223a1eac0550b461264165c68506360c942dc888884e30bcc17d887282e3015434985a3107220d440b849908fa0bec2dc867910321e6c1928f32806301541f3836b096a00c440641438286240c442857311b105b60f184f109c60c0410486910b2d01560b688f900a905b602a8001099e2384263882c80ab168c00084f109d617140b8805511e605b440082cb0f621cec21a88d1089d05b647987c70042005c0078351094a122c261844b0ad601a43fd810501da00146f2853917cd015600084d100a90436022820480db0c9c0f6405590021bfc1ea817104e200041a886490ca6197c02a8d851b02361c2f784fd06a235c429584f109c6165c6c1834700d901560b884f109c609c42cb834700aa36746cb8d991b3613fc29485ef00db17443dd88d7120615b42a4405582e2223400b800f06e636e46b68db70bde01b427884e304e2165c0b88db509d61714479820f0042005c1a980551ab6087c0d18a7f116e043420f8d3080ab14d4010801700ae05b413a86f50dee1cd4395862700aa10540828d3087ab196c000427189e213ac13884a50b8a05c447986a102cd09c627584f10b8a05c433482711bca123436588f302c105c600084cf07aa000456b817107ee1414430880107ce10d42d18353089e1d4c3d482a50932217c34283130642205409982591bca113407f88bd076a1182282c00106a212446f2865b0a0a198256bc00106a2196c0b889098e9639a209fc2f903ee04fa152c2a5121123ee02282e705aa081247cc355100123d61a98351092602641e448f386a612c405b83dc91cb13c4271835306a23f641e483cb0922166237fc6ff100d0d5634b83549047055c053435586aa1fa22a8c11b1a110d5647988eb0cd612cc82f8861105a1a341aa84770aa232643aa8dcf0fde20344728b768dff0fb43f744c985e62dda1aac8f311d612cc1aa86ff0c5e10cc21a868d01fe23d41f7844f0eaa1b4c47c84c9104523e629b84c091eb1a4c47586ff096623441aa862f0866196c25a866b096621840078e5507ee2232479c693100d12e623f84b891e314c46e6887691df0ac47b048eb8d2e3aea472c2f30d1a2032470c4af002e0d4c00e8e5b07b523461f78806916b0fbc66b488d86a222347b3837311470e04667488d86a235c41c68d96910710fc0768f6e90ff392419f4879a0d61d52416c1331059214619d905e902b214440a486b81ae33da25cc4b910cb380c5c248618262124c6f24851876a2142416c66b1f250dae248836a905719ac76047b98a6203b436f47b785460cfa3c9c0e302891e1630c8efa8f07162c2da474f86220512358c2ff0d611c96308870b861609a237cc24106663e72365c669026212546f246c38bc204ba359cdeb02791ac612082a704d118961798c8c8c0b0904153860386520a3a2adc2b7030a09aa29bc3b501aa23ba283c32503d910e618d907c881b1d546e785ac88130ccc5e8440781aa33521b6ce43096d0dae1a983511ec506660e6819885971f1c7a98810854b0ed441c4271802e003c73980d08287050c46b85771105050e2b7857110f1040e11e8f4481bf128c21540a78f820ed44064029865630e2013c6cb014d0006007801700d213ac27183510286000402880270bd2155a013c14306a2000402885e906a20004028840906da194432380270d02037c0e086ff0052103206fc36b00020d440818da51b46355c2f78e9d04ea14dc06f410386ea363c6c68d530a6a17bc74e827501bf404437a40298a0e0db45ee850706a200043618021002e003c06f83091c96042408a8406804f0d4400080510c8e1944204836d06d60b2c0108017001e009c01483751b4a368c28485ef0ab6355c0e08d451dfa094c21c86eb0ce21c2c3c486af1d9a0cec68a82a501be04541388103080d156e6d185ef1d3a09d408d86f10dea34543c2870b0a0e093c30282a50ce20cec35745078042003c071402786a2000402886470ca20db41b586c30a42008400b800f1ae6363c6c680271a823bb46a9874f0236105420f8d131a4e042408283311c6a038a013c36b06a2000402886471b1e19446c685ef06da0b2c0108017001e009c77e825308721bac338870b0d5e0cec1528115183e09c469380df0207055c08144c59d42104221cc0271dfa142c12986eb083b1e24302440d80020db408d836b06a2307c1ba8d1488130d44000865d00a1101e1b5800106a234ac1ba8d2686db0dac00083511ace0dd46b1436b86a2000402882cb0c8e2d7c21c405195ae0dfc1ca838b1ae900060a180010bd201441a888a306d30dc41be8cd282872194415405186a2050a000c3510002014482a865119d90146000886106e20e243288cde80030b2c000841508720004275801706a24154676836d06d209c4323865d00a233d4310827511e233046a58e1286d30db445a835120aa33b432384e309d60d4482a8ced0aae0ac4664836d10c233cc284800119ba0dac1b48cf50bde101c34086250f1a1e4c3c286f90c0e39b41298cc1038232fa203c4e309d60d4482a8ced0aae33740008cf5083a33cc2f7836d10c2))) (q (q (ReplayFast.packedGroup 6 0xd40448068841b17942cc4089802600d404480e283e7153475f40898096015e02282d505c61944133404f88e2119c16e846d006635240378069002a016c02c8155009e10ac323805702820a040b0405785ba0b8c147804500ae02245f08bdf04a22ef2044c045011204645e78251180d022617382dd044230ec5d58c31182a106c108823880af011417182d504ca0b741478057187630c460a8be1083609ec571405780ae044408c8bce80af2ef408f8bea809f000433782e308da1932017c04b008a0b541718c33009e015c0e9805d05060d4c1328eaf17a6011460582e708e20b54233845f0cd219ac2368b9d0406387c0f9802f152a2a5c4f886eb023e044406a84890f12321c5f684d101122a4464f849909761d546e78dd30a1608321a9c04f008a015c77c81d28507013c022805703a601746058c3304a23ae45e9405780de013e0228c0b18660b5417181db009e099c64d825312120114605810d14b207d40f983be809f2dd461986531595012e32e804b009e319c2578b75050601640228c0b00de3abc03481c3173a00e461181f3189a015c37786e50e3a10c43a84283977212bc5ba804518160b9c16a82dd00de070c611822104220d4c02d8eaf173a080c141435388ce0b742368bed02aa24ac076835312f112be633837f1d790efe5ce8cbd1929013e27584f1009613fc32a865f09c612bc76c8ead07ce011401c802d09ea300c60d8c6b0ba215243b6876b0dce1c74784804f172a2ec41df8e7889eb3b6401c8ead06fa13d42e885490ed61c747698bb48a0b011460381f509e913fe086865f1db113d674b8ed889e3342c27584af96ca0df425744eb872a0e0432f8c6089c7011428084fd18250ed6826871680970ed42718ec30096138e32e8aad18fe2dd41bd8c66887b01145aa81f516f10d56022843d06aa303a21ec1f503e62e82086c04505ce0b541018cbd02190ed632e843d189a0ed463f44af8cbe2dc221ec65f08790ed61c18ebc86ab07dc5c543538cbe10aa1a8c2a311e104ee06a813a868f0004104820500f63832168c001065e078c120879d181204dc1698e8100463c8c7f642a585be0b44132416da10e05b2143c0010a3604a210ac001004a03420b6cb1308762c6a018c24118a500061528001088a1fd2000c0010fd200c41aa8810829b18643804031896a0d1c18d87b50062203423e82f30eea07b483e87550ebe18642978dcf0d7e321433c8625067e17f42f785cd0ab2140c14d88070ec61f2c3c685550c4e198c20a844c806305343e0849900621b2c34e8807046208cc3eb87d10f9605b47ff844f0fc21d4c6e587a91c9a1d0c3e384ad0ff505b61f3869d11ea1bfa0a6c4b500023892039ce3d0ea9008617687b6803b0cfc23d8628802f3dc410a81ec801f0bc42654001801e00044088691104500060398801002e1fbc23d800f050e1aa440380010062126425e87530f522d2c72b87d6802f003c0ab87c102660ed4406866909223e1a007c7c70d52201c000807310020d4c1a8800f003a318c3e083b5101a165483d869107ce20441938016803b003c3e386a9100e0004039880106a60d440988493013223d441583cf07ce20442ca8327101a11f400bc14d19fa1f5a007c00f00e620043f7847b0d521bfc3e38001002e007425780b90042138a007c07310021fbc23d86a90dfe1f1c0008017001e007404e84af017205b4271c14d102112be03988010fde11ec35486ff100e000401883530f2a0f943eb84af064633f440844c7864e1c9c21f8f7687831d4c22742878d5201cc400803107ce3b3c37f40218062000401581e30f2a0cac09886a9060213ac010801709ea19ac47084af1a960bac6f286cb050e09341e085e103710f0627884e30782165a203c329080d130e1538e34891b12645a543d5864a33f2015c32b1bf5000600083d50f81000600087550da61f4417c8f8d0fe90006039880100560f9c22784350001118617c8f8c880f0a9c77d43d58d5201cc56b83d510c212a4226800087ab01cc1fb802a82870c9c3934053868a076a015c02b09e2138c1a983510d52014c47240cb8bba113a035c47d2125014e83686a10b3100ae03988010196005c0078351028611846cc8d83005601ac246402b86a2050c2308d831b320f5401581c7091900ae0a1846106a2360c26180530a1a00c46dd8d991aba015c26384310de21b9c015840719fd131e1a8814308c2360c2468d988987050c2308d9906a2360c1ea8b49091b0dd4675446187aa13c427185e50b350f5627884e308c20f542cd446182860d446cc8d8306e636d20a1c6a90d42050a203ce8d07bd0f5601884f109c617ac351859e86d71adc33c410d85ce0432165c37907263332018c031054b01cc400405589020fec06b8bf88063015401882a508f60f5446042a5854a01563548054854b0dac1658499054a12f21eac36b059600c42d19083177d0dae01880ca859701543498810854b01542d187530f520b2a138c3210e51029e2228406806301541a983510062029c2ed906c8063015401885e306d500c601880550d26168c152849904e211fc39484bd057a1d543698537027909c602a8693054a00c42d1883508fa1ca418d86a9104d029e1f98054806301541a9835107ce0dac018906d014d00c601880550b1a15ac1f3836b0d26204440682710f5a) (ReplayFast.packedGroup 6 0x17f42b5835e815f00b43ce832b1bb6078c17f8de90406063c2cd845f015e3c1a2cdc2ff03c6080c195802d1de6146c5d48df306a61e54030802a86d3078c01682ff0656166c5f882d305d5014602887791bf20da4666459b865600b401d8c091d2116664098dc9106d16161138fc504e900460088007013906060c0814a8afb09047a0456d8b2a2e222abc715004115262a681d68a73324c1ef80e70b46315229bc43f097514d630c80e48a5f125c27c40198032004c238452d887e1d6a295c3a10622165469f80990f3e3802294c595170d149e24c84790d6e16b2209cea10825149618d8020850f078c1108df1050e080a290c1e3011a02bc7a8450d85e21acc007450b9b9612fa282c31b05da12245c645018dbe052a27fcf911f1913f60768f2c83ff16fc2dd805683fb07f40ff82ea89f71e5c2d0400180f600ec000421389ce0aac12084e909ba084a27cc479097513b625084ec89eb1b443cd84f1876208d4042856b05b513b61938dcb0f5214cc34280a50b461eaa275cdd70c49138e1fd849708450b56171866905aa01141328616899b00fc65e83650a3a19fa000c0011ba112be000876088e30004838426d800209b2233c00110b106ce00081b288bf0004623443d80022f22218c00117e90fd60008fba877f0004806436b8002404a1aac0011f7d0d4e0008f3c85cf00042c242dd80022d4a14bc0011e2d0a0e0008c0085030004606427b80022fa213ac00117b1095e0008bc684ab00045d94253800231f2128c001172508ee00085d2804b00040124129800204a211cc0010af9084e0008b6683f3000454e41f5800216c20f9c0010c6906660008f7e82ff000430a417b800239c2086c0011cc5015e00084f880470004011404b855638d2017c037033100b60168649009600bc02b8547008a074c086806f15590436025804500ae00bc2a381d3021a01bc5ac838118350436016804b008a015c017854703a60b8c16e829100de05ec0868b5d070230b20bdc04b008a015c017854703a601bc5c1838118ed043629684cd008a151c0e9843504ea194c271810d0b8e178c14b8212821b011417182d504ce19a43358a6714ea29dc5398a7105ee1744065c47d09320daa044c14f1da9015e01684d1005a1924065805d00ae19bc238846708be19ac236810d0d5202247a683e4821b032c02e847108ce117c2368eaf1d72387c0b440cb80ae012c017802d0a8e01140ed8aad1cbe242426680cb021a40e2065c04505c60b5432982670c92119c23686a902f6032c0fc417b8cd219ac5318a6b14da29bc534832508fa33f2035c48117f1015e02b806b00de168c01684d1008a0b8c16a804b0ca6099c21a802f0a8e19a4335817b14da29bc5348aad1cbe242424c847d0976178c08687290eaa29ac52c8dcf0cf505ee2a384d1008a0b8c16a865304ce1924233846d03f22424065ce33089a02fc219406b805e012c236845f08ce11c401686490ca6134417382dd044e018404480a500ae011417182d504ce05d421a86690cd602bc05b806b03f2032c3a5406b94da29bc50d806b14d1032e0008043089a37442194057805a1924025802f0a8e0114173847108ce0b7422f846d034a076c02b822709a2022675c8eaf1c3e05840a7902080af0004336866f02ea069c27c802f0a8e012c02281db0346069417182d5005a194c13384350cd219ac2d18ee500ae15ac2ed86db07ce133475c83f703f2164c4c88089151e2a5c5458a91090209c2044c2fb131a11f40654057805e151c025804503b600b43298ec30a45013e01c8362805b00bc76c804b005e02240bd85fd008a13f40168c0700ae151c630852b211a299402786e70eda17442a4404f98c20de42a3908d008a301c282817e805b05ec2fe804505c60b5413384fd072a0df41c78c03009e2d9462d802d18d607cc637852709f61db437381f502fd07ce0228c030bc604340fa85d1152505ee5f9817b03e608e41be838f04a208ec7548ed884a30df4000866f0cda3b646398c6f0a3a398a11dc23906fa01142938ed918e6300c7478bcb09f6389c728423982f607cc6488ed900020114603850102ea151c337866d0a3a3a3c73184f9179e299464785251ca2172411d4089805e02240bd81f396e20df45b2417b872a0e0463040898096011401785471bc1013e02b837d009d015e61882531921013e6398253185900be017804f0cb619b402580570ca2011433782e705aa07cc04485130a1e0814022817b04720944603838b17fd094612881f519160e2c628425194b2094c62b838b192105ee0228b5d16aa10f40bd8b7e811319b433781f3008a0b9c16a82dd1a9a02242768fc50aae1794354820510ae2172044c0010cda19bc0f98d4d0c8e19a427c8521021a022408682e705ba14f4111854b08da119c214866d0cde07cc33585cf1dfe0d545308a5714be29742d38a3083e7000436081f2847330c4614838b16b9084633786690a1e165a106c2a11fa907e602281f917f6304c12a8bc083f32f6c129825717890226287820c809f00bc70b804b009e196c16e82e30112191c14840898c8e016c233846d1caa002c2148108809f196c17382d5008a012c02782030cde11c422f866901120164037806900720fd42f48a2b079e154c2cc408985ba119c0aa846d0096013c238845f0112387c0fc86da8113)) (q (ReplayFast.packedGroup 6 0x3442b5858b0b1a05d4006801502e620243f587c905e6121433c87a70d7e0cfc14d8ffa805700ac068c7d30462200a04dc669203500ae2b5858b000a05dc0bc802d05d60c341c0401f803e1f340bb8173005604e404d80d11192036436c87a7046a15ac6e38893067b3fd446140d9891205dc0b983b102fa02146f3889281a33ff4366409b8cd20f0c04d402b8f9a00ac33483c301a100ae3e6817502ee05cc06c832b00560f0c18080290cd623ec10184f309ca05d42dc80b70b2e02642cc40d98fca007e3e6817702e60cec1b4829b067a167c06887bd061a2e8c101856b0132202400f879b09e613942cb85a105360a8422f886910b63f9c06c883a8b3f0da414d833b0272026c2cf85eb1011167e19d82a30a19026e0b9809a86d30cec0b983690272167c04dc30f0f06026a2cfc36902720cec1c0c38102d10da619d84f309ca05dc0b980d10f7a0c345d182030132165c2cf84f309ca0cec06887bd061a2e8c0bb8173040602642cb85a10ad60cbc19a83690c1a0bcc4044369909e211c4218625090a1c8438b40d18f7a0da419a80d08c2b0cdc175460d82ea21dc2f0871711b624146e78485204903660bb8c80803f003400a801f02f205cc00d8675204a17f423e848504ce036446945e18bc221da304ca170a6513de24386f288d30aac13343c3865613da068c69f02cd026e006801b013603441e1809c813705dc0b9809b08d2034204dc17702e60c14101809a8c070bc4243813c8b63169c62a450d87a2224a257c6d30eaa14b21e8c7bd05e2143423f84af11da22947f086d30eaa338c47b83d1171912be3018899095e130467c86d3113a1c5c3aa86250b36224424d85b1107d180e7fa847f095e130417a86d306320c543aa8849116214b42d888dc8a1b0e043de88fd113e3fd4471438181b214341c0830706761a9c068450d8f7a180c34a80d9056e1a9c28643d186320c6c18a884f120a0f4445c460385361ef417880d9055622e418a833f0c061ef2286c86905360c6c286800f09fe0c1c38b8dcf11ce1c7c43d45eb860e17aa301c7170da63e3c476423b855208ea2f5c17902e6176e1338c6d04c9143618d82f102f205cc24485db177614322f0c7151b961ea42e9443d85e62e3c33b42c5887a0b146fe45dd893639322edcf9b067d13fe17884fe8ba714cc7e78f5287a30cc40ba817901fe0f422e7c47d0975172622f82b705620a6c04d87d90fba08f42e488091bfa1fc22e4c69d01a1166e22284f8895f12bc2cd45a1866e167e0ba81770c110d0e24a874e81a31f943e682331005026e1a0802d068605dc0bc82eb001a005400d81310136034227bc17702f20c045d18f5705d50f0e2ca830f174509761578175002a007c0bc832904ba0f0a273c6d31b9e13c2081c13902bd03663ec80d902ba1a7c273829b05720abc3de886710c6040c42d44e78f92117e0ba800d002a05cc7fd43c382ea05e430140d981b21fc213fc62104fd036634f84e502ea003400f84f702f2185c071859f0b42057c22f80d906621a542d8880909020f0c40d889d11523e3c24e86d10a1a1ea414d8f5f1e7d0f0e30084e70f79036634f859f0b42057c22f80d90b920bcc300881b11223e3c1e18fda8b931a7c40440d98b92229441980d9117117262e48bfd103517262e48bfd103d172615185bb847a37f222fc893104a232422f84830c021b5439f8f65118e16c445683c3020516c60ba8179066203fc31b82988b431a7c0ac87d90fca20242d0869510a60c6c21e45a1863210f621e85ac8b3f035c3ec459b9052034c44c44e78546344415888670a0a21a2257c0d501ae206a234c30f0405117e4128fe111850bd617a8b8c887b1e9c35f802087870a7c15088928703003400f817902e63b8a1b4c1310cd20c446f942699caa0a5212ed02d0521036614e80d884af0cbc0f1822702620c34175824704920a1c0468093004508ee0d18e348343017c3b340af9c1625844b4856f12d5009605782d3005a0cac60481e305fe0b84740823b06d209a413281850ca200947c5817305a2191412e851f06be170c32285a3026211a4170846f02660bfc12b81a1144a29dc5418b7b0dba22043508a8486bf11a4237842909a205aa0d0c64508d211bc09981a1143a18845108653085109765c08c9d070231d20d0c5a308d211bc62a8fe501ce10cc1af81a104ba29d21afca8104bb18341a9425793de27744f38c5501e6039c21989ec815f00b419581e305fe37cc6ed80af04ae0f0a08dc25d1972347c08d8d0684bb097465881151a190976088810f198d095e19582ff06d202bc100826b03c62ea428b802d04ae12d4094825d181208ec04980b71c810976100826b0a2e19f46f98c090abe176c32b859704ea02640b04129844e04a41104257815e0da412b825d0402319212ec32b05fe095c057802d0f3a376c0f18dc70bc2097433f803d1a7e12541af4257815e0cac0168ddb05fe37cc0f182570787371c0c8803d095d0d7e73a80111e0d095e057832b03c60bfc016836918120804135851706be024404b83c50786160c21e823b04ae3e2c29d8da912a21344028435f86d202bc100826b0a2e0d7c195802d1bb6078c604859709ce157c5d7823b1e9e1944067435f815e021419581e305fe2ea40168df318121a8c3568b4f03ea1e5411d8093012e3ed43d189d3123e) (ReplayFast.packedGroup 6 0x25618884230f3e19ec1a1408f811e0254011440f8a22143c1df434b9c9218921a4c44511890b2634b880e858f10fc22288de8297052c22287f28297052c3df85cf0caa0d2c23e86670dc6108416387e708fa0d3c1a4849909761d5439e840f0bfa1d7c35f84c5019a0b24312829b0c021b2c3ef42c7918a11f41a7834d0cce126477082c109761d546e786770ebe1afc163907d09b2135c26a84cd0c4a1e2c30346db8d46059a1a5c5cf0caa1efc1a581570f8a199c36d86e28697202c2e7865509320d2c06684c50fe5180618d80210fb5108e0218e8f1e6e0efa1e2c653077d0d2e3f3869d0f7e19542e7860117860d0c24c866706920d3c1a686db09763b843aa873d06960efc2fe840f084623a21a5c34906960f1461e46018b9e19543df84990cce0d241a7834b069a18040458c3d1dc11b6e23c87f2898b0d241a78479098a13e233dccbd077d173e3df814b0db6203c2e786970fcd173e40585a10ffe173c33d8693100919ee1f6867a8b9f173c3fc87c50fda18bc5cb8693067212ac23e866b100a08cc3e78bc3019a1b94812856b01322f0c186849302620e8464b8c7108ea0f3c12c820b0802010c07e817a8dcb0d241a787a10e7e10443f946e3869e0d34096849b1dc11b7e20080f701b6370a2e7c49b0b9d1b362d081688c0311e423d88cc8b9f04b41a6834f0cca11f438187550b9d0b261a7834d09760b243a982c305821c3a266c2ed05460b261a7834d002a0b1c1648ee08297052c3f94423846621f2045c311092a13341a1804301160d9428c83be829719540a58423082a16841a5844d18b917b615585ec884711e424e8667069e0d34770442182ae1f120a5c14b0b420d241a7834b084220bc24b84790a5e1d4c3aa87410e7a108c208840f01de033406b85fd10422074358816888431b6c36f86cd10aa1684480849709020d3c1a58601084214bc45586190ea61d0421180e701de22fc19882ab1df51b3624085a1069e0d2c366884d092e180429788410ea61d0421180e701de06cc4224421869e0d2c2108e050a5d1b360ab848106920d3c36684110e7a1d5429786548d9b120430086650b420d3c1a5834d0dc6225445082f3092e13e477087530ebe0b1c3a086bf0d991b8e32a849709f20d3c1a5834d0ea61d7c3a0870f0d7e108c16382c101ce03bc088833f036622ba36fc5a106920d3c1a588ff120e125c23c84f90ea61d543a0873d0846104407380ef01ae22ec0d988a68db71a3440746558b421ffa0a5c5a1069e0d34096849f01da19543a386b90dc6052c164872f08f21ffa2d0c5a10d561f9a366c42302220cfa2d0c6a70b411ace01684748b43129440286b30fda1a5440786cd0f8a08c42d087d48dab12942d0c0b70b411b36016831b0d661fb42768715046600843e787db0d3e0c1c40586250cc208c43ef829b05a21f52300c349069e16b43008e5c8d671acc35388048d970c2479c46b387d61acc33dc349069a19ea360c31b05e919ee17984850cf51ace34f880a8d5b120c06a8ca51f1d19fe12088d48cf715bc3898b768ceb3ac4778466185e621da32bc56f046919561a7834b01da108a326c2ff1ccd18d60a0902b01c518b62fe8dcf20b118a613a81548c2f09041548c691c2a008a167c1e3059e091c1028df1007a008a2f0c32f0346088c2f082df05363162306c679090a120459745f59b961ea430445ed84821c2a2f5c3f10ed117261978f5c88a70bf42f6406b888a16b403587a508a61cec2cd45a187e216722cfc41b082e347216bc2d71be9166625283f11d950f6668e8d25082e3482006c00d07b10e0600683808003003400041ff801a07fa12bc00d04ad084e006821285a300341684347801a0d1a136c00d04d9036600680d88a2b00342fa4431801a10c21fac00d07e900ae006802a86d700341b54175801a05d21a9c00d06a50b9e00682e685bb003416e4297801a0a5a0bcc00d02f10a06006828084f7003413d4275801a09d200dc00d0035094600682508473003411c41f9801a07e20fac00d03e907ce00681f2833300340cc417f801a05fa02bc00d00ad008e00680228a1b15ac613400d8f9217240f7800c89e70c1c72544e581ce3eaa271c3350135130e0c485b4897f0bcc10644af892219fa22fcb890ad617b21ecc0b10156008c1fa901e85130a2414282ea87a3091c7ac43c38c5a092414943bf862241221c6c4af17090e061fa878e86d3039c62a435585e21c5438b8dcb0da612fc089813c821f343c0878cc886a311e44a6433d86663d6a0bac2ab02e90b5633682d4863b10dc27141fd808a07f2189c2ed06a104ee241813a85c304cc6f7428b870a0e32141c2d71a35097614f87088033002c00c42538652130a0d9c2ab0df100be28a802e82f3024c1414177826a3c320bac32f06a905ce83283d881b30b740d940d185c22fba015c333077d007e2878fa680370aac129401590fe12ea006c7cd02ee05e400f800d06022e8c2b58005002a0d0404d401586022e8c00a801b0056055c12e402b82ba055c3e987dd10121f0c2b580eb063a1ff423e849b02961b743ec8dcf05ee19e200dc30102ee05cc1018015013205e40b9801b056a0a2a00ac80902ee05cc1808203010a2e8c2b5826f0f7900363e6817702e600345d18dc7061e0c3428683d111920cf4412400d803e1f343f2802b0626))))) (q (q (q (ReplayFast.packedGroup 6 0x272c18d81330a5626d423d83ed177e33f42d18979066a078c3c780b7013608ac062c285018a042211ec0e1135208f4163c69d04f309e44e789cd00ee24dc07089a905e61a4c4e58e29136a3f4c300428388fa032c28681ec84f327340638077126e09e407089a905e60a0c4e58e29136a08c44bc83350f1e02dc5e180bf03c614842498099061a117c110820307ce018c7168d3a850703844d480c700ee24dc8298e07136a25e41f4814b06360bcc23e87f7097a2efc3a987550ebe16ac2d487a91b9e1afc4a78f3f20b2409419f85ef0bfa140c2b5876308161e344c5829d0c4d09e64e68077126e259417d80e1135208cc4e5822d12f2312c4da8577090d0386063807702ae24da063c0e1018e1a444d4868f139601dc49b82c712ca086e5e68600818f273c10d89cb01c2318c48e8077126e04cc06389b503c22a241f689650ea61ea45a5897903c60cd43c780b7013613dc0628029050604260318108818f01dc49b84b10436272c0708669026612441d082c712ca34fc13c89a9018e1e3c30042c78436272c13c8233135109e635080e084371a7407041658b1612c40998d3f09220e841f9907b1ca6147416e8ece81c305944e580e1058e259403b8937179a25e413c869701c1059634980e1858e25944e684b5139e05944e586af01c225e42668025131505961638965139a01dc49b8e0712f205944da86a913520fa410d4165939e01dc49b82c712ca381c4bc8325123a273417e816507e61ea427a42c7939a247416389cd123a16bc4da8077126e312c4bc86a909e113de4d48e1b177d086e18b891d05fa318c25e87550ebe305c35f894f067e061410d898a81c3247424687a901c10b1e4e582c716f913d634285a31d9d13c611689a8899b24747fa89be83bb0bf4266407783ba01dc4e444cd8da6373c5bb84f1136901de34a807683bb051c25a81dd02cd121611889ca84f308c44d440e185fa1b443a9879b01c2374a11ec2331395077634b807683030c9c333812d1b961ea413c870c82cb1b443a9879b09ea374c4e480e181c226fa078c2ff04822204266407782ca26a403b8979139e17d438a80f113160c9c01041658b4a03c44c5807712f2273c2fa879b0b5a26fa078c07712f2273c2fa84a101e22594117822d139626a40b2869d139905963a98489123a05744e4859b137d03c603b897901e21a744e5823103b903c603b8979139e273407889cb0462169c4a789a918aa039c0b280eb133505961598241080e191409740f180ee25e44e785f50f361c5419380f1123a414c4da84850d5226a4179833f204a32144a7829b183903c603b8979139e17d43cd86d1076208d4042856b18f2253a03bc9cf030208f403b898b01e21a744e5816509ee144203bc077047b259434e89cb0466077635089a880ef19a407881310f3a00944cd89a90d3a272c15080768303273c4e6823d12ca0bec0c089cb046626a44a7832b0e0a266c0ee879b16fa15b20c0c9650d5226a44a782fb0302128419382b10bc231642d182df0d0a193c3d880a50dc214ca166c2410552316211ec9cd139e03c4166898b05ee174c4e5816503c60cac621879b16ee26d411e815d08fa27222e9c9cd139e0b344c582f70d5226a40c09001129d0b3601289a905e603c4098801b030308344cd4165935201dc14e894f2002266a078c0f1139a06040a3869f02c903c648e818113520bc425083270ba625940f180f113161ecc34285a30caa1dfc10d82cd001e310c38a4655864e1b7438b8533067e029414e8227065e266a2e9c91d030226a417883270cce04b4244894f1b961ea42e981a31336309413c823503e21c32078c0f1129d169635089cc830324742d289cd0d4a06044e445a586560bf47f28965091207744cd82af1fcd122624486d10f3604fc11a456d8d56272227bc32b0942078c2b68c43136a1d4c54444879c76032a11ec32b03c62e24621856b1f59078643c8a888303051c7204025856a0092078c30703c640040c28de9133616d4042856b04de27342ca89b501e226a4159802481e3121c19384f70f32426a03bc20f063208cc4a789652002078c4cd8077131606146f4808501e20c1c2da891d0ad613dc56489b50b2a2732078c23312ca078c4a7820f2002266c03b898b1bd2128404c89b5041a39341798dcb139a1d4c34f8a89139101de2508667063204b4176823d18be21dc0c085a50e2a03c46e5870d0a6601dc0f04601846225e22e7c159123914460ae89c8899b1b743d6888b1fae1864073840688af056c4e442c785fa1e9435e8f8d137d052e163814b02721b321a7c2f119190d362668056859318fc20341e183c21b1a163c2c705910d2621a8422858f19540a5847f069e0d34333812b09323b8422284570db205f41a48511064e0c8442582c7113622cc07f85a18c6e101a288c34f069a19540a5849908fe199c0958ee1058e052c32a847f02560d3c1a68f7d0eaa199c24c8ee1097a0f9c21a87ad08410d2632a8499029611fc1a7834d0cce04ac77083490caa12640a5847f069e0d347be866702563b8422b86d90e2e0bc418d833f023e130222bc14b0caa11fc095834f069a199c24c845689b318cc315805689af07a41fa44d5854e0092266c3ff17a9052e2d0814b0ffd131615182c488cb12b40cc8154884711945a844218d0a1a0c2d186190ce9) (q (ReplayFast.packedGroup 6 0x3663c08712819f03643a380d9138e3aec38180d9137a033c34e89d907da113c3af86bf0eae1b3c0d689b104c6264c17682a301ae00847dc8125062e268c073898111de1bfa131c69d13b21254186809f1e6a1b7c2c0823112ae26040c282b71c5615340bc40d9889203620d6c6330d8d036638180cf01b20c6c84a81ed0eea1d7c35f81ad1d76168c34e831b04c6169c5cc82a5863600844b742638042263a0d6c0d90e064254067869d092a12d404f8f350b02059c18d830d095a1ad4371814f0dee051206cc4b502ce03644c289a70e06269423d8499019e1a744d68a8907da1d5c1ea86cf12e6425c06b81ad011626520d6c29f02e73dd409240d9896a059c4d38703134a11ec24c80cf092a12b42cd87530f521a7404f8f350b9e26b42c08995091a0c844b986b5016e148407e843108b9033e067806b096a059c06c831b0932033c3818173138a26ec300875f0d7e1cc20b9c0d9019e1c0c82281ad0e561c0c82280cf01b211243ba834b02e506b6179831b09320c3421a87750872032c00a875f0c3215ac14d86bf0c4a05cc3a680ff11aa0a5403082df048e148c10441739332149c4c140d9819e12643819045134a0fa425e87551b9e1cba067c703208a033c4d889db137a271c179844307d2113c3aa8dcf0c1a32142b585fd0816255a067cebb0e0605cc82284b50b9e098c22485d3138a26ec4d083590542033c3728d6307ee000c15b806e819f098c38190450892173c2e9831b03da168c21c86190dbe3cd40b9830d096a19fc1fb80d90a9625540c282b7035a033c2918eb905491b9682284490ba627144dd835907d235fa33fd045086a174c4e289bb13420d641f482a10cbe35822e9c7750ebe1afc3aa8dcf06360bcc64287352049098e13185cf855619fa131c70302e626944d383e9088641144ca872904e218642d18263029e174c06e86e484c71b7c256830d0f1e173c13180ad04f602cc219843101263c822d6c9350b5a24b23a3c445138d1d1622289c48e6b0cfc399c56b0bfa102c81f473180422642213c31b05e6109c1f382828e5f269c4d785ad13091cae07f8eb48e5341f421c832113291c8622d8ef48e3b1b8c0b3406b938e264c06b89db138e01ac4c9471384820a62385c5930b06015a375c6eb00451c262cd89c28e0b11f423c89c48e0714ac25a90530d5d1bfe4ab89450a4a25221e4c6111a7d067e1e4819f0799161615b858482e70c343cf817284b7011412d46f99ece0a2c4518d7088bb0c34371814508ba12b437283dd0b460f9c39442a584060b7c83c82a48def03742e946e3811a1b8a2e9c0fd01ee174a377c6ef04f51bd6319842e8d8f18ac32286c68c530cd431446f385420a8c57246f181ae01aa377c401072d1bae0bd83a28dcf11ac77846e5895a0c341f28f15074e0514371c09303311a3e0f1868e8d9b17ec02b46b58c663b4435a4545806a0d0a0d6c1ad0a891b2e0718023011a0d0a363c581077d1ad625a8633085e10d40f683f70dd917ee1ff85fa8d1f0c346f1467b85da401233acf510045148e04685228a9f12a41cb8e890851098e79a80d90c6616cc7b540d9847203642a782628cab2c3458385ad15cd189e15184450029183e23c847b148518061f48e4686db11ec49d893507da1234222836c8be305ec17545e18406081c2878f188b770a7c2dd45db84f603f42e9c199099b05ec266429d853a251a2e7c973136226b44d38499091a0fbc7218e46800f004c00380e28b5f04c40f186350182026a173c3a11ca60b9a2c8c1ab01b1148e0498022881f02841c0cfd107e90c3e06b8124845711fc23d8a0c81170c3c19a813103c614743348521016e1e3c1c08289012608ac045834306a60104207860f0b22148a2c0c5910b02015a286c2a9030a090428681b48b4b0ac43088b5a8b2b09645cb450d854a385476281e501b6008a26dc50d09b5162e23e84bd0e8a3d1a2c2c1851e1e075a2bcc481204915b628186070f12144228ec66d1c6d052e2bc877302961cc226dc14b09b514460a587328a1b052c35a44f783ca0fd227ac31f01d60354653424383c60c3419a8133169e2ea47b981f5044e161406d8c09048611b483144f1980a0c2412082ab1e723f2c00c843104ea3f42266c3a71e950ace15980ce890f0bdc71444858da6373c44083b1186e08d222fc2a11735115e120888081e30a9c07842dd813237fa163c24903f909e62228b3e8437111459d41dd8c320426203847304a5038611c82ce818f124469f83a10b2a11d42f88c4f0a3a38bc005840480ef031c3498077021225e203bc9cb018e07744d48077126e2f34070410983ba26a406386930909031e06389cf09322724084869f139904264e78279123a07744d4831b04360a6c0ee89a90212259428282a11316253c4cd8285860e061412085da84f3031c4e78499139201dc0ac893683bb01dc49b815b03ba272211ec3011c960a9c128819117b9077606384990d2e273a070c23312c9031e07080c70d3e2722070c077126e031c4e485cf139a031c4e480e11352077434a89ce843713fc4df41dd8436272c18d810912ca031c4e48077126e07743d68b4b0d0a25e42d18b988437031c35389c8821308cc4e585af136a01dc49b8c4b1dd1038603b893708ae031e03b8937018e09e416380e1047a259408489cf1352086c4e541099352) (ReplayFast.packedGroup 6 0x7c02f8037030a0204788853f1caa10cc22d84010ed21e4c0cc4081896a00040048697010102261f789c281030e84180876903ae08a202fc4a903a6017c18086510c8e1da4377401f8952076400f805f8a763c4200fc1d903a206243238185095211bc563400982aa02040008301003e0ab419484b507ee22d4016800900c2085c3448215051219340df8713023500260408001003e0ab400480891d6d002645a8155010240bc00480a50002007c15684b503a207640c481850c8e07fc14a85e701ce017c1d190950d9601ac0a4836c817334e414a876f1ca9020604080010602007c1568329096a07040d581a9037e081c1258eaf01721d72125c3f71b620f7a103c6970001070625a83f70102000400f82ad038200dc1ef82070c8209a2103c01f00020ab425a81c1031207fc25483f70b8a15941ee41ff8952162431c81fe83830c0415681d30c8e34e414a855f040502e6101820705be1db433e8581051a17ea040c4b507ee007c040800106020ab419480b91bba1a5c32386a10cb617842af81c116d2108a05cc02d096a007c04081a90356000418082ad065205540298189030e0854375876d04ae0bac02b824707520582040c001003e0ab40e881d9030e000419484b50c8e0a4469c8295048e157c0808674803f05540008301049640bc00f8061042e3c1473d86891c2608546f484e9049a0d040fe401f865a0004125815500b20c0405c8081050e3c1425484b507ee007c7438c190d422da2196c28703a20cb40ec436d92560db4499401f86023c1400f8e86865b06140aa824b0952002400083010c8e196c38e82d3085e10a41a0805f0ec50ae66a18a5b0409092e25484b507ee092c0aa87971d1610aa125c287000212d41fb84a906820ae476d87670f2e0f7c7c28f4d173e092a15cc3f703b2196c1d2429793b20fb44de4155800212d415c8155074e235416f824700020c0419682b9029e12d414b83f7116a061c3b7874a874f12d40008155029e12b4059878104f610042154155865a055c3508697095a05543a680fd0f021d8419684ad02aa03f407b817b0e9a04cc18083a704522da474988fb040a06142c147818d420ae418081870f021b94709805309ba00cc3ae4781830e07442c980330aa61d72344ce4f1cf6080a12bc3290a3903860d780e1042a0baa125c4ab0d1210ca014c029035e095a124c32b03c60c043ca876902aa03f41258f0681c309240d880e08ef306bc0144771895616223b7c1871d351dae385876a8e9f12a405c8e4f01021d3a2afc1010abd1db616f81e7052618ec02b4769812e1da20e0c2950526070478e4769812202643b0455f8e9a05841e8c523028203e41e843a589520f7c1ee8eb1074a1da200fc01f0abe165c34885c48ed705ec1a347698a7e39ba3b1c40102f61bfa37bc66d0e1623ea37ac45b08b22d82237c46f0ded17c68138eea86970cac0f1830106963e2c0348eaf030e38aa1a5c65f1822196c354805303b2061c0d284ad016e1e3c3b080f7074e0f741a583f68b27061c0e9458386020cb476480f7049a17c21d1c14f02c10a1e1a280008497078c71582870746061c1258022853b016476a8069095a025c01c8ff30b06164c0a7829c8ddf081c101870b05be17ea14ec6f509b20a720ccc16106823e7a085c3010dde191c2a9854d0216015c38581e71fe60824048871d033210ba085c3ff02c2053c08546ef8dde058209ac1351c411d860b0834108c91d7678d82068ea306145ee8de88e9f1bfc23a474b84061dbc08d47359cee10ba395c4ad17491bbe0a78053030e1bba1d4c1e700460ea404147299f0a1712390ca2514320f54511471d9cf6017c2174713a05e0024071451b8412146c10141d79d26171438581d68e0706bc0808eb68dff11b480382ea8107008c2918082885710cc324842a8def0ffc8038c3500ad1bae07c817b05111b3632d86510a9a1bac61a86cc8dd7401c21446e58cb6191c29e9031085d1b1e5028b1510e22c8a35ac3ed07a919fe6ef859a8147184405187248c67090431b832f05563edc77d4273820203e41394615821a34e2306c92513b6271c6f683ef13b1180643889c687970d5c1e545db8bfa102a2e9c553202d138e0f184e28b7f0e841f983da8b2b26144d389171fea26ba2a5c9c7124a264c7fa89da88bb0bcc1788922885b263c4e189211fea275a1fec9c713860f544bb434b84f609ca162c1351f650a76390842d1ed20ffc38540018002417a139c6eb0122008a131c3fd1236034c4c4420b9e063cdc10542599ab209cc6b541d783ce08220d6c66b03c618520cfc19f1785033e14e89448003000434980ce800312d40b38001019e18bc5cb80a1067212ac1868259016610bc219845b07fe10040ff8523052e1dc41a58035008622d413141a18412081c020817a81ff017c7084001819e1a4c79381a1096a3b5c0008167017e3c9c255868d0672196c07f80fd035a197c3ae80dd0082075c4a4894512aa253481f82c4834312d42a58bc3061a0fdc0d0845d0ece1b8c73d454b861a1c740a24001896a1a4c31784ab204610a42a5809900020fdc3cb454b817e059c0a78339172e06b43cb85bf00860fdc3858c4e88bb05143b3814f1c710d2e255814508b610ca131c4b5019e18bc131865b0df1067e24980990742067a131c167067216520d6c5db052d))) (q (q (ReplayFast.packedGroup 6 0x399a1d4c5af06850e9e02280e0874b0aac77b428785560a1a130c2f1074a098443b86d10232142a1d2c4c105e2098408f887686bb126c1ae43a387da1d221aec44510d500d63698460800300d44ba9095006a0004139822f1371000601a80010d3226f401a835f06ba000401a849909761d4c0ab82b312650db63d8842086bf11144d9435d80021a6401a89bd093209cc4d9891906ab166c701846086930acc1e042c782ae24ea01ac3e90069085623d8214806b0d2400482c700021a5c01a434986920b1c000835500121a5c00e435b82ae411a1aac00908f612641ea84bd0eaa373c1a5c9d71e8e25a201ac03512fd0d0622787550da60d021a4c6a900010d164ae874913410d06543874912450cb64ed8f4712d90b4e2a08bf685a3039c05285a31ed50b1e350800085671ea46e584a910be3f5c445846b09c90ab64908a8712d1054e0a98910810f2494043896c803b25b411789d8800300740008790854b0bbc1798ab0853b0444039408382f6020a14ac30d0a19098623f8354803b0eac00e425b84c2096a148c4370a5d0a36194864c80ab10ec02a427f864209fa144c00900ed016602c86fc8477078c3274213865e08ea100c32f042505e6100817884ff03bc13f4287860e0b4200ec3e900390a0e18b831b130109ce004896084d711f4179801484d30bcc1788a1084c70bcc141425785460bb400a424b89361eb436e875511163d4c7eb8533097618642d180e7014a0d22124c2fd07661d520aac86d03da02940aa423788f611e4595421f8ade40920e9c47f08f627e20ddc3070da6003c7c7829b090a29320a4c35d06b6136a00ec01d1d7500d64ac897503a6260200ec1bb003a00d42e78148837700243c882370012087c0dd82490932162c4b186f10b9e256a124c009210906ee10f823708fa00240dd801d04921c5c38d8dcf0e76409425e849912da15dc4de4249845a060a11bc1bb0012007481d421f801206ec01a85b70d89085e2228b42842b162c7a3857708aa0ee20ddc01d037626c40ffc499135e07fc2c589a483ff00244af41bb8012066e34983ae814f415c053819b093212f43aa86d3037627cc2c58a00837737b40dd8b06814f2c345938a07162e2a9c24c80a6833728246f68b18803b07fc0cd82150636126400e85cf078e12f43af86bf05490076004897112b225d415082ef00390856346898103ff066c004869d0d89075e38d873b0e8e113a053c47b014d066e4b9868d000215ec34e819b03ae0f544d641d7845e2c920e9c4990b1507461778c8c838718944cf41bb8e5a2a1c7c68aa2814f021c053419b954a0f54554418b810a04ea0c1c21512d5054e5438958815b3cd4309805680ff066c020803d068501ae0198544806b12d40b3806b02a602cc056800300fe01bc0348237038606fc01a826b0ca61d9421740ad82a602cc056806b001212d40b4876503a60c2424a8431040e184484c814482a701ac2548153030610ac3cb85e30315060e001806f095203f403f80691dae00dc0e181bb1cb209ac1f286531d61054e0998009096a0fdc0e9818302d101fe001806f0aaa0adc0e0406b801212d432c816902ce01ac34e83f7062212a40c1876502a610ac23586ff00fe0f6a0c1c4950d1a1a7425483a507be1e5c1e281830e5101ae25a81670012074c34981ff07ce17a40eb87650166081c0e8806b0e69075e0e981ff0bd2178c1f38693096a059c254800907ca062c0eb842b01fa0744395806b886a113c3aa875f1b9e1afc0a4806b0e5e0c94398822d042b18944ae41d1801207420ffc1d3096a059c254800903fe1d94059842b08d60f6c77285df20720704103c64b0cbe10ba0ffc1d3096a059c254800907ba0f7c78987970b6610ac07e8e1303a2075e325865f1d61074e25a816700120fdc357862f17c6074c3b280b3085e197c32d81d083a70e94050865f0cb603f40e8d0390383074c77781d881c3078c070411b93421dfc48a400980021aa40044081888a270a004c00100120094103800100120cac0f186a10e0a01ac24c8081023612ec25e843520fe0f9c6e485390a9e087c373411b8ea61d546218dcf0235020600084a9001212d42f88157016e409c124834b04c601c425a8449116a02020d4c93f033332ac4d141558b460f7a0a4c97f12ee1bc44b7411b8b5a24f2004c0010d520022085c5a703d901f64a989431296255c23d86b48013002400086970d421c144a9894312ae01f405cc5a70a0d02061fb8d1680c3148c0a08f58803f24ec49583d5127d002600f8009000212d4040830106520ab405c902f021601840d58f051cf61a2438582d3058d042e31b83011d6e34e412983a30c6a2f0a05cc637029e235414a83c305be091c03081ab20161daa040c081003e00041a2805900121a5c3508ed5053a01a405c81571d5e194c01c8e5918c618343a88ee7085a0f9c1ea83fd12de1bc44bf40b980b20a74034865b0b2502060008341005a007c180808100c208dc372835f00a60acc0c3876301721164256874e81731d94215408180020d1400f8009096a07440ec8189030a196c085864706820c0409884a90d99007e103801f0012000425a8fb1060215043b481d6803f00240008301003e0ab40408637017102060e881d9030e191c139829480bf275c49e8f5513b5007e25482870012000418084b50682) (ReplayFast.packedGroup 6 0x18842d1898303061a744c783ed07aa25bc7ff894483070c6c0f685a30872186424c895b030608b400a896f053617244a2421b8636126423d82a305da149400a871b087e1cec544869d04350ab600f833b096a1abc00f847b0353000403b843f0eea1d7c35f8525063612d439889450aaa1134213401f803e26c4000801f00ee10fc23d827103520ab41a08345061d0d560da82ab0ac638645ee4345861619a40008b2100ee11ec25a895f126226b409983ed045e12dc4b987530f521d0c4ca83b30f1e07a40b480fb086200a2187c2ad0352000400f8077087e2c841874341855a06a4000801f00ee2c8423d8271087e257c49889ad130a0fb4117825d096e25cc4ca87530e82252405b878f01ce40cc30c8d47134d0c3e4af89ad074626ba181c241055231a41fa886e859f31a430b827b1f510ab60d48001003e01dc590847b087e12ec3aa8dcf0d3a0ee20d4c47b0002007c03b8271087e2c840aa81a905590b0e347800d04750ab6098847b126226b41f684b70ea61d543d48dcf0e8612344ca89730036022c39741a9800206a403b4243826a038a0d4c69d08f609c421f8931135e06a44c2824312e60c9483e86190c422654155824106623bec76280fb01ea0fd413d84cc835301544d340e183c60cc418681311be2081447d808d01c20bac11080b1059d055600f905e805318442f6401f803e00a40008077087e125c23d86a10d6e0cb2014c47b0002055403b86a913b200a424b8487023500a64c9815700510556000892500ee14b43aa8dcf0d52276432b811b8d42276a05ac41105861b22014c43f127e06a411384d51301007e08d8157000211ec03b843f04e20ab400f86a312760fb40aa401f800201dc24c847b09761d4c3d481570e861a8c3348303026211ec49d892f07da0ca400f81e309aa00a404d80b5048e148c1d442e98ea61d543d48dcf0e8625747a389a0858f188421242b3933e12344b842ad80020ab41f6807708f609c435482c6855b11ec24c800100ee10fc25d87551b9e09c41ad800100ee11ec24c843f09761d4c3d4874304e20ab4000807708f609c4354849902ae11ec49e893b003e121c26a892c855b055c497411b8d42046a124c9630e7a1b4c21f847b07f6035409d8f7d075a104208dc11b054a10fc24c847b09761d546e78249055a108448742ad8da6320c543896a84930a9423d8499087e12ec3a987a90e86046c23d84bb0eaa1b4c1a2834107fa243c6e2896a82371a8435482a502360fb44eb82491241046e1528499087e11ec25b87530f521d0c3aa86a906020ab408d847b133e0f544b842ad854a1aa424c843f08f612dc3aa83010566135415689211246121c48942b3893210fc23d84b70eaa0acc25c82af05d2275c178c3d512fd0ba66e7865708ae263a159c92107aa2442156c4b90efe2642152c00100ed0a1e1558611185e3f740f983f51df509ce2fe8f6484e30c9c4414249849214b2113c323110507c624482f3184a06040f882348103006c1748286800300047938227010209c415682a504e60bbc4de849900120bc423c823704662aaa152c69d0102089c13882ad00120a9482282b305e30d7c14e42b3893226f2156c31b062a2bea14ec0150542265a100c3ef089d064e31b832f02620c24155820104823cd41d287031d2a015c07c81750a3e064c011826703d2096a14bc31908bd089e1138081134909c61ed84b5044e059a130c2f108fe126c18c82610976005414e8f6e849705f4573422994022c3c5508b0709320d52007c7550ebe1b4c35f84c1001e0a8408f8af9153204fc06542278d2e02044de82270d5202040ab8499116a282c139891905f212f43aa86d31f1a26ca113c2270d2e02044de4227810224cc040849913660acc2cd41ff87ce092a0ebc7550da6029e48c817d130d021e14f830e8103020400084b5010e1a4c2e180b707ee0f7a043c3e9010e020400080a7204e075c004896c814f029c043847b093212f43af86bf07c207fc177823309960856150899e83ff021c23d80810002126425e875f0d7e14945df85a30676002425a895b016e05a44a082b7044d029e043808100021a7405341d793460bbc18a82a103ae0cfa0c1c2ef05da256a053c009204e029c4b689db134615dc3be40a7a07a11ec24c84bd0eaa1d7c6e786bf0306132c7a382a11341021e00480810002029c04383e707da0a5c4d68499016e409c0ab83df133e0ab42d183211f29021e05380810002021c211815708f626c44d684990ae612f43aa8737204e265413885a3016e08a44d3839906b20eda043c087096a07863508168810f02040ff80a7001202bc21581e10932021c10a89da83c3162c4eb81e1124510ae487896b12da126422940a787d20204053869d03fd0f9625680b707c907fe0ab89b102ae07fa211c00902ae257a113c335044e3dec16f8c6908c9029e34e80090d52029a210cf4712450ff6487817d12b50f8604083dba04e00021e2c2f31c510f0e1728056810323ac04040a98d2e059a040c0a901020f0c1f6893a87870204054893f0012055623d8499097a1d546e7893b1252411c350823312610206054847b07860f9c1f68297064e02040aa43c381520f0c004849b08f612f43aa8dcf13b20cb44b682330d4226c21e1c47b093612f4159c2b30ea50f062cd893487730f844d743b3865e)) (q (ReplayFast.packedGroup 6 0x7c053418383d2008a0aac24b14010526155845681b3284c13889e0813703bc3108d46809b0c1c09983310556090479c8fdd04ce30d4617825b03e6086a00fc001003e026c349847b096a1a3426f8077087e054c3aa8dcf009a352c2e186470c920d2c1f683f71aa9013600f804d01361a4c19d83ae813711ec000809b0e361cec0a980768137000400f804d01b2026c349868d08f62f3403b8497087e12ec3aa8dcf029225fc34980770d1a10fc24b847b09761d546e7816302932f34335847b0386087c0a4815515ba1314560417f812602341fa862882c708c44eb41558cd618c414a81b308120b4c5cb41498292070a0a9c4970a6d052618b82310042254c14a898e814304cc27982ab01422f7205ec91b150e258a05ac0ef01da24ba026c04d003e000405a80770d1a11ec24b843f09761d546e783b8813702d475d404d803e11ec000809b02a602d403b8995092e10fc25d87530eaa1d5c3af873d1b9e1b3c34989ad0d1a26bc2b78b770ce60afc16085fd009a156c4a4404d8cca1d04077843f092e1f8c23d80cd0246269c1fd831d0e0217fc208870f017a0134311839b073a052206cc0b520bd026e00f866b096a054c120809b09aa1e74170813102c5026e0a9801f0cd611ec0008155013601dc4b9822712620a544a4409b82aa054c00f8001030611ec21f849709761d5439e86d30ea60904183801f066603640c78133186a05fc53c809b13d105fe1208333055205fa0c7c47b087e125c25d87550e7a1b4c3a981d1013628f41138ad081b31a4c23d843f092e12ec3aa8dcf0da61d4c120830701b20284363818f140e15bc33985fd08d1063e39e86d301362c5c0c2cdcf0da6322206cc47b033a074432b8ad3044e28fa050c1850cd60c1c0da81e5066609040998c350322063c12883f5172e036405041d193ee089c4ef419d95aa089c520418384820c1c1998a030d262c740c18b1f1d4604cc61a819d14f605fe097817f0c7a06ac71a419d855229ea0c1c3ed1bda2c420aac153003e0a9434c8183033a17f40ab869108f610fc24b84bb0eaa373c0aa893b1e5224f20cec3330cd60c1c120813105d6079461a82a71d8a08f4238840700c638d20c1c01f02a60a9434882a7003e090423d843f092e12ec3aa86991b9e060c49189210ade19cc610890c830711ec21f849709761d5439e86d30ea60c1c242809b1389055624b847b1106089c15e897f1c5225f20a9c01f000202d403b8497130a1a344d78693090e26b205ac697003d026e09583fb1f1a04ec06a80b480fb07a41d9406586763aea00fc07d003e11ec000809b00ca01dc24b843f09761d7c35f896d03a2268a093c43f0029019623d815502a601dc4d18497087e0a8407784bb002a1d4c3ab82bf0e0e1b3c13e8127024a067403280cd0b0a255a0aac1530de611ec03b8497087e005417689928137055403e801f08f6000404d818306120a1c03b8497087e12ec3a987551b96373c298893f065a19a40da81e90606255a143c09b12da08b44c041838002007c03e8155013611ec03b8497087e12ec3a9875f1b961afc2988183130224fc4b689570466068c7e689d883070c5c1168021152d026e23d830d00ee125c21f84bb0eaa1cf404d89c712ae038612082a9030a0994651812e813701dc23d8497087e12ec3a98dcb0a621d546e7813103060cbc0f1893f13260bb407089db0136091c4ab82498d1e09d411d40e19fee19e407089d8830701dc23d8497087e12ec3af86bf13260a0c0104153862a268a07ac241066204cc04d81e5060e30d4143407d8306007c23d807d054a10fc21c87750c42054c07a82e912ba1a74119899e81eb11ec21f87750eaa373c21c861901ea08b41198f470492084c4a9869d12a909264bf869d12f903d623d843f063607b42d184390c3209c449482ab0bee03d4120894109620b3a0a9c47b087e1dd43aa86d3087218840a9895d150e24520a9c47b087e1dd43aa86d308721864124822d150e054c109890c849311ec21f87750eaa092448742ad8c220d5404f423f89ae06d20d0c23f0a2101f600f831b08f600040d0807d00ee10fc13884390eea07b431087530b461ea434e82b3173224ba0fdc1851c5501f60d086690306007c23d800100ee09c434e81fb02621e74156829500f90ab623d82ad07da169439042ad8b4a288a0fdc47b00ee10fc3ba87550da6169401480cd0c0624320d0c499003e11ec00081fb034201dc21f84390c4226841e2899e83870bcc71481c28343007c0fd818308f6000403b8851026206844eb801b07da0bc20d0c43f0eea1d546e784390c3209c418d84990341086e27b85f683f7060c00f831b093211ec0008077087e10e43ba86210eaa373c0fd89a105e6416433c8733002908266e782f320b219e400a85fd0ad60a6c361846313cd07ee03b847b087e09c4104824108f61dd43aa8dcf0872186418d8499034224f44aa8295055630bc5d3866d0b210686120830705e6416433c80150bfa15ac14d81a1025e099c47d81fb036a249a104c47b0eea1d5418d849904821b4c18382091246255415584c1030a3b72104cdcf05e6416433c80150bfa15ac14d812f08c624320d0c30705e6416433c80150bfa15ac14d8f39003208240d082d91a72018c77d40e18ad603820c1c01f063611ec00082ad043601dc21f843903da) (ReplayFast.packedGroup 6 0x49c0d0c289075d029e0d481a1014e25c20e1c3f304c5029e23e81c302a61d546e7822d014e41644a3895d0ad6176a0e1c289045a25720d4c6930351049e24b831505e611f41508126835306a4179847d054226042248d028353068418a847d00560a8431283ab169a10f438a871b0f521cec0d482a1062a070c49284ff138d070e23e86250e361cec0a980770056301436f8747089e0f9c0dac4ad074209ec1ee41a98a0611f424c86850ad212f42cd85ef0c0e1e1c3b9822d0b9506864c181a105420bcc7dc871b0e7611f40a9828903522b0c24c859b157d06a61168a970932166c54741a18d26263a0cecce920d20df466d4189817e399204dc09b0e721a1a04dc49d013506163d686dd0c110286050805682ff03b462a407f862212547a4807e82530b7c122812882fb154c0c481da82e30ccc71a8efb05a61a2a051c5a702e1028619781a3056207cc801408ba0121982039cc210ced015618381fa8057003c346801f1376007c015800100ee01cc4cb847d02a61d7c35f8625134900ae039800f0146015405083090cd606d40458631081200ac5cb8219075d0286007868d0141036609881ad048e0922050c07300aa028c007801f000201dc82281530eaa1d7c6e786bf0caa02844dd80a788fa4092050c693014215ac05784b302620c340d68df1048e05fa050c0a115d608c455e40a180420c5c4ba405580aa09040518309001e000431881b308120aac03181051cfe006428f860b06d5022e349800e80ab3aec02a8691001d0156007801f00021a5c05380d90002007c00780a70d2e054c3a98dcb0142022c51a80551485022e0a987531b96003c00f8b910115029e34b80a681b311f482d905706262bb2053cb3316122ba42628b28814701cc82f40a1949214c4586408b8a62089c567402b8556090409980a109e6079c617860b005501ce34b800f803e26f4007800100ee007c4cb8029887e12641908621002e114483e400f801e067405386690052125418882a500e6022c07a82ac8117003c053819d003e00a415280730146036484a831b087e054c0f6875f0b4e1afc2928233157a022c54640d9863610fc24c8aeb05da0a8c11b80148147007c4d24073887e007c4d2831b00e60614051860f087207b430c85a71466084c50f40a381da09c462a85a706a20b341e34073803e261c18989328053068421f819d014e003c00f8029066201cc1858241055603d41148a0b01461e1421c4073803e282c0eb8152805305f40d48029019a01cc23f89e101da31542d38351059a074a039c0d904e2054c0398a3a835306a423f89e114020c4c4fd41a981b209c451d86c1146906860ce80a7001e007c0008b31161208ac506831b04c20bd41188a4515d22b643c7830b04820aac051419d8d42029a0c2ca47046e09c20beca47141e11fc13841559bee2df2053d04502fa007c007800100ee10fc0a987530eaa1ea46e78743014e05540c2899f15f206a45794185803e054c3af86bf0eaa373c3a987a9087e0614246819d161a2b6c21c85250c3229f41098aec833b007c0a987530f5210fc3aa8dcf0ebe1afc0c2848d02662df40d48aa1159e006c00f8654830b12645858b3706360bcc21c801520b2149430c829b0bfa06845754155814e055c0be40a78002007c007817d00ee054c3a987a90e861d546e786d3087e029c0c2815515e606a457b418594222c347c78b2c82ab373c3698133033a12345be81a9140205545678aa104821e741838045030906765858a0f04d214140ce905915d62abc0ddc5fd0099029e000801f001e01dc0a987530f521d0c3aa8dcf0da6029c4ff8af915ee0ec438f8235091a021454c856b1bfe2b12053c01f001e00040be80771376007c0a987551b9e1d4c3d48133137212345be80a705fe05244fa801b13f105f6822817d054906a618d90250b9a07b20bec271003e24ca007d095001d005e3a180ef058d003e34e800f003e26f2007c17d001e007c00081a9002e01dc21f81530eaa373c4dd84390c320c6c24c801f05e6416400a85fd05360a740d0c309067604c419882410bee013479c8fdd04ce0fd412d81e90f21005e0d4831b0676007c0008017087e09c40a9843903da29243aa86190c42168c1798dcf146e032c82c82ab0ad617f450f85c90816412a00bc31b09322ccc52282f308be2bd41558b29088a13e400b87531fce2b620bec01f02fa1aa458741918f5e1ae46a3417d801e007c000807704e205f40ab89a4824710fc1fd81530eaa1cf420887570d9e1d4c3a08bd70c323bec073831d06ea048a0bec6a91475003e5058001003e064434e8269001e283450980d91422125c21f8153063610e40658755002a18842b58dcf054627fc33b89eb13f617f47f7840b13f208b44fa400f84d206840a987550ebe1b4c6e786bf21363e3c0be8c8d001e2ce45778afb204a07440fb8ab2801f09a40a9875f0d7e32343aa86d302fa3e3c6e7843f092e0c6c21c81ed0c36187c0e181bb03ca2be4104800e83cb373c18d81ed038607440f28ab114fa08b47f78ada83cb0c6c0f680cb033a19dc2ac88750ad907461838149165906ee1308a490376067451341c3912e2bb406586770ab215b20d0cb351666126433f8b28833b1dd409fc0cb0eaa1b4c09f4191803e1aa44d2418f8cce0c945eb87110c36187c0d040a78da6)))) (q (q (q (ReplayFast.packedGroup 6 0x11e423e86a10d2e2d140798afe8247029c0018031000205ac354869704820ca401586a1056a10fc17f84150296054c0c787530eaa22043d481230332279470789e28333090415a8c2f06520bfc0988bc3186a07cc084412382a61d546e781810246294c5be8a2e8247054c3aa8dcf0ea61ea47078a2d02461dda0b5c0a7000600c400086a10d2e1aa40b5843f0296066a0c0ca4b16fa28a20b5ca390052294a02fc0cd0646125c20a822701da114428080e50536186477d84731c69007e1d5801e800301dc0d080a70062000c02f80010d4600c419184a907e61c14224886d014a167202fc44900bd04361f3836d042d017e35087050d2e12d4350800102d60024191849b10da12ec7b7875301ce1ea4016805f021a06a40cc81df05f6060415941a9995625720d0c0a70062000c0d08449000206a4350814b0a0e168c0dac4a90b7d06a634b893e83431a8434b814b034241fc05c893a8343294c5278445033702e449f418f94a202e452a418b80f6008a0b7c47d08f22d020a5c47d08f22932051c57105f6028a018c96f0006029c34b892b00623e2423e8cab029505b613889808297126c23e84bb0ea6372c4c0832720fa3f5c30c80e7080e25c2018c49b0d420ad4570814b1b9617745668329006105960f68c2b10d9052e3a981b4821b029414684070c0a18ec7d88db10ace0432053cebb0007029c00181650d4225fc0ab814b1221059634b80a682ab03841d7414b92ee074c4c040a78006029c4b941498356012a09fc5f9049902ee33f8988800702ec00180a70d2e2612063c157130902ee00180a7130a031c05d8157051210fc4c98c630172263a05dc0a7000626143508003014e26140638157017608bc4ad413d827a076205dcaf113fa2a4c09f80ba827b016c0e040c78006029c35489848007000c34b80c68257248443889c28217275c490867f1385034650a815301de1d4c3aa87411b9e1c0448d89c312c61c7c4e240c78006029c25a816909660ce4335819b001200ac1848133180a0e842498099178611d406d80d1080a13843058e2f079e07f413382b7129100ce12c8d2e8007000c05380c70d42031c48b80330055031e063802b027a417c602810b025601dc21f83250056422c0f685a30291048e23e85fd1e7203340914149896216fa085c0c7027a0684192843f135e26b423e810a827b031c4d8412b8dbe06a2063c157025604f400486a9018d04f603b843f02560c94015813d18c60c940858920827b12c450a818e8257055c49240c79242248c4878155091901d6490892316fa243a00ec6d31b9e00745a284611575007623f82fd0cfe19e455a85711685000e00780a70006007403a8e3f025601dc00e8e3f08fe1d6c3aa86d3018e0be409e80d5138d031e00e8e3f0eb61d5436984b1026619a44b689c70316031a095c0770eb61d54369860113b501d61d084b1075611fc09581330cce1264192814b029219c4334849102ca11d40f68bd709760fe42d485a70eaa3b84369873d02da186c0b780d502763d9420880750a12107437d416f8792258a0b6c289156d0526192849908fe04e403b843f03da2f5c25d85a70c421d5436986c705fe1cf4369816d10e2052457e416d96822ae458180d504e601320a5c325093211fc05d814b02cb12d4350816c803b002400e800908fe0c940b28963088a07b42d38968827f002424c813f02ca19fc4b14165864a126423f8449029712ec0f687550b4e1b4c23089c2827f11fc19289d70e8a042a001c139000604fc0a5807703ae05bc1f9847f157610fc296858d0eaa1b4c39e8b4507f6035409d8411010a0f2a001c4b10266059400141d780ee0c94258847f087e063e0f685a30b7d052e2588139026607bc00180770296276c0b7ccf9138d052e0998139096207bc00180bb80ee00d421f83250cce077c17c847f02561d6c0f68bd701961d4c3aa875f0b5218842ba870d0da605bc0c780bb027900d603b8b3d0eb61d5401a89c4827f029c09f86a9136104fe24c8133027212c400480030756173c09f896b029619fc54d414b85fa0c9424c86670b8e11fc095844903da2f5c25d80cb0b5216ac30e87551b9e05bc33b8503029504fe099813909620024001849903ae0be423f8449027e12ea0ebc6a9135d074e24c867e8377110c100419588f225da019c69d0a560eba001c491061606547d1800305ce00cc74140f58bfa156a053c0a7005603d40dd896f079208cc4ac41d18e361cec0e1c59b12ed06ee11880a681eb029c07a847d046225bc11989590512049c0a989710eaa18b402640f5814e08c44bf40a7814e0cec0dd81c313ae263c07a83ae83871a743498283005626444ed85cf00ee1c140a9875309620fcc1d084970f521bb434241bb814e070c4eb81bb131d070e34e89a103861a4c4ed41c3893200a4144903d191a1c6c39d859b138906ee19d802b07920eba0dac59b15bd06a61f981b4814f029c0d4897d08fa263c2e7807702a61d546e786c5037641620d4c0a708fa12d434981a913020a0c4b782ab0b9e01dc0a9843f0eaa41f46e7861920b2250c2fe8555089a198a0d4c0a70d2600ac23e83170352264c116895b0512163421f81ed128a168c2aa8fc083530c5c349802b08fa0cec2e7807702a610fc3aa8dcf045a41642fe804d207225b42aa81c2814f029c4cf80a70676) (ReplayFast.packedGroup 6 0x269c22280870b3500de0068931132a0d744d3400d801a000401b8eba801b027c12e8995003202c400780010172269c08585fd135e14a403f83bf0b1e15fc0f989490346003415880a100d6152205cc9a7013e11e41388930813f04d404f40878eae1b3c7ba8086813f02c408d89b0801b0ac400683811ec100de81380768057078c197851d03ea078c197851d1bf606c41d382390409000e07989948003000404f8037093200ac0018911170a1b4c3aa81c2813f00040ab8037093200ac001897303a2149201bc02b01622602015c0b1001e027c19284990002000c1d0802b07e600dc0ab86a3027a01dc05c8b850da21ea434285a31de104f6000803702ae00ac3518003071a02e649186f1123500de015809f064a126400080030d3a112409e870504ad00ae04f84990002000c01b815700562e1436886d30f521d5424687088057318c490802b123500de04f832509320004001814d08f2111401b80b9135905364e1814b8462269a04fc0010006027c09ac6f1021b02c44e3410b81ae042a04fc09f0162046a04fc0b10002000c4ed89b1138e0c5c010871b0d3a1cec0dd89d8806f0bb4313402b888a02e2000c02b000224b449a802b013e1bc401b893c8057043404f802b026a0c9c0a58077064e1c14224816482971c1444141358162271c4ed80010de2264a086c037013f02c42f3810d127624ac49f8b4b013e1ec2086c019021a065409a807712ee02c44c08327088a07b40a8907c826b0654058816c821b04340a58077029a04d419189c3088a2f5c283815190da3dbc0a7c61905a1053624d8b4b0f621cec2248200829704340948271026b11e44e141298b4e05fa086c0b113260434093c9db0de2271a086c6a11d7502c605888eb00063f4c01540b181620432085c47905220fec21b841281631a4c05888eb00563f4c34b83ae816304d44758129051202c424b843f024e042c4cc89770586253209ac8eb0d1a002459e8289092e04a4176824f0e0a00ac1518015062e04d44bf413f8de2258a094c12900121a4c34b8f27075d04f64d781378de2269a09ac3390cd60c345e181e3026a01c2094c69700ee1a344d780b1134d043634b905e82170a8c18b826a81b30c3406c4017893a005a082c5c107c903de09984e28003093c00040c9819204fa038c63500e103460c98632817b242c7fa892c8163103414840ab9a6636cc20c8d9c80fb1d0c36b867a80eb04dc03e4035817a26ca00cc019096a059c01a824f004a0002029c43f04f100de25a86da806b00d4354802b00323aec03a8037003202ac03b843f01da014c058847d04e2220c0a98cab057a1d4c3aa899f0e82373c34b8677168617f406840b182de09c434b8b4680a702ac03b843f00ea0064029847d04e2220c0a98cab057a1d4c3aa87411b9e2df433b85fd01da02c434b86b1156a053408440b18d2e2a7a029c053015601dc03a80370e0a03b421f824f00020cac1848131003209c40a98cab0ea61d0405882410d2e3a545a2817501a31c040ee86b081631a5c58240ab80a601d424d8037049e000434b8193015605bc4cf831f01d6177465581510dc210d408640ab893602ac23e80b101a22a7c54d859b074212a442f875281a311f424d8b7d19f6373c0ff89a28163112465540ab8e0a26843a28caa80eb12d400c8167003224ec01b807500321a5c49485e716fa1e9404fc73b078101d600c893c80a7006472040378d4200d625a8167003300ac127800118960062014c37b1b3d007667a8cbb083e337200cc24f000212d400c801d0d2e06cc0b4814f180a103a00ec01d02ae13c430886ae803b0aac1208133066a05a417f8e9502ea39ac3584019849e00047e9824f000212d400e8157092630143578611013e0f242c780ab096a00740ab86af0926027c2c7856b012a18446028037082a093c00083351fa204a401a82b708e200643928bb7034a05040148eab0f1d00a62d1843f092607642a38d3b07ce113c3ac86bb0bae267c01489d8806b10fc01a82910112113a01ac7530f52052a00ec4b5006e05a435084b502d2093c0008025142a054c3aa8dcf092e105403a8053006a00743108cf9133102ae05580b108e209b415b819680a728540a987551b9e125c08580d113422df44ae4037849e000405b80370c8e1924322824f000201dc07284b502d21a8415a82ff05120cd47cf80fd01ee04f40828e4500a504161278001066a06340c184d8806f093c00080b7096a093c000807701ca05a435082b505fe3cd414483351f3e03f407b8037027a0414331854d0aa6063a082c6a1056a194408281c1034e0b94056413d9e0e05dc0c082df03d6041474080ad027a3c0c0c48264827b1bd47b4403780ee093c00083351f3e03dc07e84b501ca05a415a82ff0ca6196c0c0813d034e066403480371c45066603b824f00020cd425a80e502d20ad479a8b73031f015c0c1cc4105c90606783817705be3f720bbc1831e0d05ae697841f1b2900d601a896a8297251c3a189568247363c20f8d26820b31047e440e5866a1b7c60282751fa21192053c4e109ba190a02fc551197500c60c08a4c8003000421f80a705fe1054018800300560ad43508123064603b439382271b9611443a980e5089e18641f3814b0652090402f840704a61ac428f8063142a0b540828199205e05dc1ef414b844e)) (q (ReplayFast.packedGroup 6 0x1e3c044811d00fd03f6000806b01ce01e406b815700fe1a34015831b0546008438c86cf088e0492048c23101110006048800100fe01cc07e810c82371c7c3d286bd08c201e2086c23300c90006349800081fb000434980010d2e05a40008bcd02ae01fc08d808881231a5c000c00102ae014c15a86a1001a1aa4039807901aa02445fe856b0ae217f403286c3007903963548072800304343c78169204e039407e807f011e0a84000811f024e1b8c032812b026b08cc039412b821a05a403f80e500f6409c04782a100021e3c07e811f024e1b8c032812b025b1a74006412b85de0ed419f412780f60c240a2834308ee0034179833f0e2e373c33c8f470ad637c4032411f82822d5c218410d80fe0224086811d8d3a046a086c10d0019046e1188072821b01e424082f30b9e023c31287171b9e19e42b582a1087a17f4116803d08160192085c10506f233b2082c0e900520e3c1bb8cde80530e4c1c8802881d30674834839506fe365a071c59f1ad1033620b84191a6d021e04386f905160b2a043c6f9010e0e1c1b78cde810f334c1bd8d7480e7021c039869f13ad01ce039893b010e03340ac8920819b038c4d680cd0e2e1b4c7c789c2819b021c07480e3135a0bcc18d833f042a038c4d682f306360cfc14d80731276021c010898f12a605642e7892100ee127406686190d061eb43d48c3f091225a2066c241066238d410981ab075e0334617802680e701cc4d680e38d56021a045c40101c501ce04589d700e613144e1408b8d3e021a039c98f010e022c03980e701da01dc2258eb48117267c04380e9010e1a7c4eb808b097e26b2039c08b135a0aac039408b811604144ec83270942021c085810d02ba2482086c0870d3e275c65380d51385042e07580ed133e168403b408b81ce04144ec8fd70dba1b4c043869f13ae05740954073821627647eb86dd1b9e1cf4043833b0d3e01cc4eb807701162484184895313860b34240815480e70cec12080870d3e275c04582f31242064c4a989c3075e1204039410b8d2a021a082c69b010d022e043808b01d31a544ec408b810e1aac4e18ff5131e26b4045896912a60ebc0f882cd133d022e18380e90cc2022c38a85f512f903a619384a1053630fc3d686dd030a1a0c7eb897d04ee02044cf40cd855209041988133060e013461a8c2f0c1607cc0a48466817710ec05d40cb893a064479f40c7819211d205dc2a301ae1ee2058c56b00ca021c0588571001a0c1425740b99a6235b40888d1880bf02e402f8121023e32b205cccb51a42047468240b1815e1a9403d80650ae6021a04fc09f01431a84006409f811e01ac2dd8078813b021c006856f00f5025e38b87191b9e1b3c09280cd17860d0c03d84c9001902560c6834c8123003463d805280030004580408f80022672044c00112f5021e00089d080ff00044d5407b800226da03cc001138101b6000893880d700044c640658002259a029c001123d00f60008950805700044ea401180223ffc015803704760c3401e401180220cbc18681e3026214747ff81a30562174c1a940118476004401ec301016e057a015c5b91ffd004611d807b03c600440028205007a0272002c56b0b0e001401540119ffe08ec0d181e300f600447fc8e751fe20d1c0c383e30a1e075201bc1e3202a37c2018c50f07c5009e336866f00ad007e00089ab12ce08b44bd40198002263481b89d2802b058c4bf400f894a11d2006c9d300030064000400991f6007a000c0010012009c24c800d01750026004800d0d422642000c00d0002244a006c015001e003401387451fea10fc14480310a0a1aa44d340319fea2e1436c87a7046a04fc2b889c2802b003c00084451235003e0138499001e00040068015004f003400080b10a95005600a891a803f04cc19781e3060237fc17580970122091c13a87790045005600085271245003e23f8865097500363508009a0be0006058800f000200346258009003200542228988802b0054000800d066a002400c80b11326263c4c4831b08f207b42d180b7046638244ad4015801a002400c80c6801b00340048019125a26241938479088a220c7b7886d00da01fc83e400d801200640588992801302c400780090002003419d806a8013007c00682ed054602c40078001002a12642928c5f0e2e1c6c2d18dcf0e76166c01b8009004e00c405b8fb0804f003401b80190162003c00084b5004e40a201bc01509320034292871b0e76166c03b80890e4500560588127002a007c01b80010162003c00c8026806f02c449f4027a04e00da00ac00d05da0a8c058807700a6125c08684790de2035c2cd810b002a1d5c2fe86cf062a0494073895713b602c40078001077e009c2bf858f03e623ba013c0b11345007e006814700c9003600686a90892003404f80b1001e000400f86f105ee270c065856b0ae20b7409f401f801a055c013809f0162003c2498131074200b404780770952375400f4027810e003200fc01f08f2270c1f78348803f0c9c09684990cce007c000820f1dc23dbc0f6886d0aba01e41cf80e9004d023e006809f010e09c426384790111021e350893c80ff053c03b406b98963aea006c137001900de2568335062219a4249813107421e3c08282c508ea025407e81f90be6023c1ff8c4f0a2e0952006c00d013e00dc24c8001132a) (ReplayFast.packedGroup 6 0xc340498bc30022078c19780051fd200c411140058002123c0498bc3002203f4002807f00cd00160498bc301a200446ec8001061a078c0ac8ca9178602340028204816f02dc05640d18002016604384cf01350016008832f03c60d9c0028223044201641f183d70a32021a049c1e3061a0344049902a8137026c00040d1865e0c3409880d1061a04c4044832f05c639f4325829881a7387400040d1811239f4171828e819f0004268808e819b078c7988df0811f023c00040cb80b6081a02cce6100b2080a062c3fb08761ab205bc3eb00e502c61c8837707063332056c001018a01344dd80b1132e02dc4d280ad12661284035891909ea26ca058c0b1130e02dc4d2806b123202b40788932816f000405b80c58d2a26f205bc0b1130e01344dd82f3000202b4499820d132e090415580b70f52314c7a9832f12ea1a9c2d38072816f02c44c3804d137602b449982f3041a265c4d984810556090419d879b0cee17f44a582cd025e1e42058c0b1009a26ea058c0b1134a13144d940b18002057448c8ff5136502b605680ab137902b6026800102b62694056899702b224644dd8505130e252c0508961046601cc7f7905c815b00040ad89a502b22464150831509fe26ca055c695000102560ac8000812302ac048809506fa35da055cd8b1b7a0dcc6d040a9815235fc6228cce815302a41c5877a8153336c1b88ce6813f10a432380288137134c028409799de0dec6d040478946011c06f40959b2202461c483711b4d023e26980288113078c197879d048501fe19781e31f1501ee055816b0836105c69440798282002203ac19f02bd01b61ec806d1ace107c6b7406d8832038a00ec441003901ae0ae800080cb1294000405f9b96097c05285ea8057048c6b9402580560092018c5d90061013634f80008097009c28a403d86c2021a015c0cd1a6a107c6df40259a5a367c20d8daa803f049c000401989160002004c0190012017a00cc05f021e044c08b8cae801b14f404340098222046408a8cb280030094000800900320c2409882ab005619ac72581b308120254031800d01ba036c73f817b047e007a006c0190012000403c82ab004a00ac346809500ee0034240863102620c24725807f04823ce428f85fd0c16026c6428b970f360194036402b804a01fc015831b00960064004800100f20c240b385cf00ee01342fe8611001a12041798677003e00f43d0873f01c10136012807f00560c6c02580190002013400f404b80320004155824100120c24098832f1d2a05d47ee801900020aac00483090482099c022807900ea0344197847100ee15f407d81af08760fec073806d0a6a012a012c00902ae01b4012807700d600ac00c80010c6e064c203808901ce3f5c37087b11eaa0392035c009003200041538241061204c472586990c7e1dc425582c9067a01cc0b8810101f20224634817b02350196076849f1b961d048078d4717ca0222012c00902ae01b4076849f082a006400082a7061201e434b802b064e3f5c27e86dd0dc218646e787b102123ce42fe80e500321a84006807909022d2c3bb8089004a0192000c00100f601da000c001015201aa03dc08f00f601e2047c69700d501ee21d8091001a023c035807f0d2601cc1198065012e01ec27584c8812f023c004807f0542024400682f301de042c04c8097067d01ae015809f01220034004808f02ae01b403c848101e601dc0758ca118aa1b742d18dcf00d6019417d8f470eee19e403d85fd036a02c2035c00902ae01b40478ca10dc21ec400c806b004a02245a580e4813f00ac048800d00fe0bcc035808f052e01b404f87150f521d0c08f409f8122003403f8625011d0246047868d0d4201fc01580910c4203bc06580788123047c0b3406b8942033a00cc09f00fe01ac03c801900e613140964019813e01fc03582a305da0244015831b067e0434048802b015a027c03f831b01ae1c5438b87a91b9e1a1406980190b460224000878f016e03dc06282d68123024438b8dcf0d1a0062048c09f00fe024404f810d0012035c03f806b05460bb47dc808f01b200f206bc09f00fe01ac17682a3024201dc478806d020a00ac18d80e9067e1c64367807901ae10ec0b94121813e0482086c09f02cd0416032809f00fe08cc349807281d3027c00f40d396963d54067c0ad00d9027e3548073013e0abc004815700da1a5c350802b094200643cd87a91fce0432050c2a90509027606789488137159c30a40539a3a348c1bc8d1e801305a483a800901d20584029806b0d2e00ac039808f023e009404485a7013601e2029c1610012023c02980a11fc61b44383800100ee09fc082400982d203a40b080530d2e0abc354802b00e602b4350800d024a1eb45a5808909aa01ac0698c7b0ad6002404e41258da630fc7f1806a823708bc032410b862a0c8403f81058d2e00aa074d07500e60194029811b03c20032056c49d023d0256184813104820ccc725863f0ee234e41498541024a159c03181b7015a0254133402981d20414014810b19b9049e24583a1001d049610c8d38824300040b3411f800201da08ec11d1a56359c08a8cdc823b047468e81171989047608c8121196d03f6186901c8003047403f80fd001a000403584c500f1047607e800d02ae014c000806b1fea01e2086cb4b011103f60f0815701fa))) (q (q (ReplayFast.packedGroup 6 0x2ec166895a800b04c404c800500aa006c4a3401f812a246a00bc01d0269001e006807480070074005804d135e001c03b80ab136201cc00189730b4e383c00b87ad12621b4c04a803f122d000e00e8003001601344d78073003e04cc04a8917134e165406a801b18f615c44af401f8006002c02680ab136224c400989490f360b343974017800e01dc00580ab02fe26c2003c00d0006002c4d38949015626c402680250c6e26bc2408007003e25cc00b80950b9e165200bc01d001602ac4d880731262057c0518016803f409c7b083691261001e2d180068007002c00180ab1361005e0cf895e8007002c0248065003a002c1d0802d0032000c03b82c5001a26543408073002e24c402880eb18aa16c42d1897302be2d446028280802f002c01689a7003e252404a8027122e00ec4b980d5003a245c039804d135e16541178bfd01ea257a001c00b005a26543408003126204cc00f83f90882005a01fc871134d00e621d804a806f003464b4009801203f2017c0070742003403283dd003200a401b853b0a2600fc02b8dc10799009600e865d0062010c014805300ee00bc01c806900b6192c01240538cba00c40218029005e00e40658068808b052c4bb403d809a00f4057804480a3261449889b1134e1284223886a807f00fc0c540478072011a012c067004900ee0618fa51cca00ec069404b87f6035409d84831949011e75780d2808b0114021804706f60dfc0188dae808b010c0238d9907220112023c04319c233ac1bb80458062025a020c019001a3a1201ec03d0a1e179403280431b8201342cb403d808600c401786e9019d00ce1ac84471afd00be019802e806f02a405880a9006e33441b78cdc806f20c40544033806e0e3c0194037806e0ddc1c18d74806f36041b88d96806700bc1be83891ae100be0178d7f1ae60de46c4402f805e36541b98dac805f0dbc1c28d9e8003017c000402b89ce0002013c6d50001008e2f58000802713b4000400f85b60002006c3f10001002e35580008013123c00040078b320002001c00313610016000848f026205640f1830d00d60014007800b000e3acc0048ca9178603f4291800d065e091c01682ea801b00040dc82bb020e137403c84cf06ca0032004c001001e01ac0ac830d03c63a9410180410199001e0038001000a0174031806b001e06bc15d830d02b232a4268800880170004007800500d60c340ac848f001632a45e180fd1a7a004c0d780630576112c00440138002148c1e884010372011c26e853d099e00f2005c00b061a078c038400b801e001418681310016004c20080c1017e008c0dc8089008a018471540238002128c2a18432801f003c00ec6a70001003e0008005034e068c2478131001e008c00e80270c86029c27784a50095009e000830d091e04c433584a7018e06b200ec00102b200140d18023020e003c0d381a500d6007429186951d4a100a004cea500110076000869f061a078c6f8851b0ac200742cb40238002003c00281a70d3e0694347830d03c6112c3158023004e00ac0178df10a361c2c74c402f800a003c0d380230c560c340368001089632f4323809a804f069c01388fb0dee1464108809a80570004251830d091e04c423a82c50116148c6544023834a1a3c034400f8002003c22584a3000a0694347852100461004214400f800a06943478037001e01a40be8e2f0056196c043401d80662f0a007c037005e0014007801c8087134c000400f800200dc0178005034e1a7c186848f0262071c0df86631c5616d428b80990b2e009c2b0800e803b00040ac81a3020e069c18681e3026205f401381270572007201bc0050d1e0c340f18e31037a071471585b5013200dc65e809a806f000415c8036805f00040ac80050346041c0d2868f061a078c098846b08da0324175821d0106030c6548bc300f600bc71881c500b100de2678086805f00c40348008800b00c401780050086023c000864709a613ea002c001008600dc018802f000a0c340f1815900a203fc1cb80c300e1014600084a300123e842698401013d010e0008159000a01ac03b80ab008601440798143064e372c38a89950042260a028c04313260c4c4d84043925e24fc498807d125900de0008031005e00dc26980430cba0142021c00117860c3403d8ca8806f00040358005057600c4017830d03c6056401b8ea50406072c0144037800201ac00282bb006200bc18681e302b23a941018df1077a072c04d40338002078c01980991c3900ce18682b900860264105403189a20002017c00109a20004026800500d60c340ac80530536027434786a71da601a4112801300b617ac01b802f1d4a00ca017c02f006216d2019c001061a078c15c86a7000a05e404884d30065014e037868f1caa014a03dccbd1a8616d2029c053072e0004029806f0d1e100414084d3192501b626183c280a700040ac8005020e01dc0f1806d00de1a3c026830d00a607240e786a71c5616d404c807b07c6029c012800109a6019a03dced3044901b619b8fbc80a701bc3478005009a3b4c000807702b2041c03684a5061a123c0988bad044a17ac05385bd0b8216e41f1804b0b6a0f4c0e680b500a5019e03d85d500e500ce05b80b90ba2267c4c78033053e0df46b2402b899e000200ec42f023a01dc220801d06ea00aa002c0010d3e) (ReplayFast.packedGroup 4 0x161ac8043006235fa001c015134200444aa40018156003c001833b000a00040af4005803a001c0078003000a01cc1198003063624a44ad80130aad00060038001003a000c19d83af00ca0e8460281310032003420086b2801b019400683a105020f72003c00f00060cec003400f80ca0004018801902660e8435983ff0802008c059827b008e00ba002c04d000600140008095138e24947c7854b0da6173c38b834f1345001600b89c7000a3a7c00140058a56276c00e8099000601cc262899312ae015411889808003000c03b8005138e003c49f801700362494295803713b615ac000879b0af1006e00289c700060cec03b800f0205005e00e800300e608cc4b6400f8006025449280c506ae034c02080850ad609bc02689da800b00740028095000601cc026800f004e08c4488400f803a000c039823100ee003c2b5802712fe233c4bb400f8082003c1ab8085004e00e44bb400580ee006c49a804d003a000c00b8929063601cc49e82f3046224ac012833f054224bc00280810179009600e8073000608c449587150e2e1ea40158743000a242a00dc0030676057c00e800300e6004c119879b00ee006c012852b006e15ac01180a51e4a169c4bb857912fd009600e80730252256200dc01d00ee000c039823301e600144a0895d12c6)) (q (ReplayFast.packedGroup 3 0xd8428980288007013419d800902060074001800705e601cc00080ad09921e6c6e587a70d7e002400e833b00e624d448d83190a6200846468077008a26240c989988013000c00f801d00e60004056800709921e9c35f87a50d7a000c09c834f1fc600244cc803501422532004c01d00e60004056800709921e9c35f8233069e08c44ad8983128a00444b74007938a000e00e8073000202b40038f8f0db21e9c26486d30e2e08cc1a7800312d5001e003801d00e60004056892309921e9c35f845d04663234118890d121e24540088910800f00740188001015a02dc00380430065001e00e80010776013c1b180090079) (ReplayFast.packedGroup 0 0x740058003134e00040218031015a02dc2238005009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26872 : (runProg 6 (evenMask 217) (s26872,get4 s26872 0) p26872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h36 h64 h72 h76 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26872 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4032 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z6366 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2965⟩,⟨⟨(R u65 Z233 65),Z4354,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z5406 u20 20),Z1394,Z1394⟩,⟨(R u45 Z2335 45),Z6610,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z558,Z4707,Z558,Z558⟩,⟨(R u93 Z1528 93),Z5701,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R Z7128 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨(R Z906 u20 20),(R (R Z4825 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u36 Z1828 36),Z6022,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2769,Z7742,Z2769,Z2769⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R Z5202 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2210,Z6426,Z2210,Z2210⟩,Z3018⟩,⟨⟨(R Z297 u72 72),Z4451,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u12 Z1419 12),Z5455,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2398 45),Z6674,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u12 Z585 12),(R (R Z4764 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1566 29),Z5742,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),Z7346,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨(R Z960 u20 20),(R (R Z4847 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6084,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2786,(R Z7777 u99 99),Z2786,Z2786⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z6536 u99 99),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3045⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5517,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6811,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5848 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2614 113),Z7524,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨Z1019,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨Z1964,Z6180,Z1964,Z1964⟩,(R u103 Z2832 103),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4280 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,(R Z5326 u20 20),Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R Z6576 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4652 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1494 93),Z5586,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z6851 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4804 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5992,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2713 113),Z7689,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3765⟩,⟨⟨Z1065,Z5064,Z1065,Z1065⟩,⟨(R u103 Z2027 103),Z6252,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2872,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),Z5147,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,Z6378,Z2150,Z2150⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z268 u8 8),Z4380,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1403,Z5422,Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z6634,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z562 u76 76),Z4732,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),Z5719,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),Z7181,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨Z922,(R (R (R Z4831 u8 8) u72 72) u106 106),Z922,Z922⟩,⟨(R u36 Z1832 36),Z6046,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2774,Z7748,Z2774,Z2774⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R Z5215 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2236 u99 99),Z6496,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z326 u39 39),Z4466,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1441,Z5463,Z1441,Z1441⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6739 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z618,(R (R Z4769 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1580 93),(R Z5796 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z7362 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩,⟨⟨Z970,(R (R Z4853 u8 8) u72 72),Z970,Z970⟩,⟨(R u109 Z1917 109),Z6114,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,(R Z7784 u99 99),Z2802,Z2802⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4226 u106 106),Z88,Z88⟩,⟨(R u93 Z1293 93),Z5283,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6544,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u65 Z452 65),Z4546,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1476 29),Z5527,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2476 80),Z6832,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3385⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4788 u8 8) u20 20) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5875,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7540,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3733⟩,⟨⟨Z1029,(R (R Z4889 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1972,(R Z6198 u99 99),Z1972,Z1972⟩,Z2841,(R (R (R Z3986 u8 8) u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4310 u20 20),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1356,(R Z5347 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R Z6582 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z517 12),(R Z4659 u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1498 93),Z5619,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4809 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u36 Z1773 36),Z6000,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2731,(R Z7703 u99 99),Z2731,Z2731⟩,Z3773⟩,⟨⟨(R u93 Z1082 93),(R Z5077 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z2041 36),Z6266,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u128 Z2883 128),(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4048 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),Z5163,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2158,Z6386,Z2158,Z2158⟩,(R u124 Z2985 124)⟩,⟨⟨Z283,Z4422,Z283,Z283⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z6644,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u12 Z568 12),(R (R Z4754 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1536 93),(R Z5732 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2550 113),Z7245,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩,⟨⟨Z927,(R (R Z4836 u8 8) u72 72),Z927,Z927⟩,⟨(R u36 Z1836 36),Z6062,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2778,Z7754,Z2778,Z2778⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4176,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1210 24),Z5223,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2240 u99 99),Z6508,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u124 Z3032 124)⟩,⟨⟨Z343,(R Z4486 u106 106),Z343,Z343⟩,⟨(R u124 Z1448 124),Z5479,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6756,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4773 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z5803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z7371,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3666⟩,⟨⟨Z980,(R (R Z4858 u8 8) u72 72),Z980,Z980⟩,⟨Z1937,(R Z6136 u99 99),Z1937,Z1937⟩,⟨Z2817,Z7799,Z2817,Z2817⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4248,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z5308,Z1321,Z1321⟩,⟨(R u45 Z2298 45),Z6552,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z466,Z4600,Z466,Z466⟩,⟨(R u93 Z1486 93),(R Z5535 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6841,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3451⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5966,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,Z7589,Z2667,Z2667⟩,Z3756⟩,⟨⟨(R Z1036 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1976,Z6210,Z1976,Z1976⟩,(R u24 Z2853 24),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4319,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1360,(R Z5358 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z6590 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨Z529,(R Z4672 u106 106),Z529,Z529⟩,⟨(R u29 Z1503 29),Z5649,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),Z6865,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4814 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1820 36),Z6004,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2749,(R Z7733 u99 99),Z2749,Z2749⟩,Z3811⟩,⟨⟨(R u24 Z1099 24),Z5089,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2058 103),Z6278,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u113 Z2927 113),(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R Z5194 u20 20),Z1187,Z1187⟩,⟨Z2198,(R Z6414 u99 99),Z2198,Z2198⟩,Z2999⟩,⟨⟨Z293,(R Z4442 u106 106),Z293,Z293⟩,⟨Z1412,Z5445,Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u12 Z575 12),(R (R Z4759 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1556 29),(R Z5737 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),Z7266,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z933,(R (R (R Z4842 u8 8) u72 72) u106 106),Z933,Z933⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨Z2782,(R Z7771 u99 99),Z2782,Z2782⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4188,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5254,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u36 Z2244 36),Z6524,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3038⟩,⟨⟨(R Z347 u72 72),Z4506,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u124 Z1457 124),Z5504,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2457 u16 16),Z6771,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3333⟩,⟨⟨Z671,(R (R Z4779 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1595 93),Z5816,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z7493,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩,⟨⟨Z986,(R (R Z4872 u8 8) u72 72),Z986,Z986⟩,⟨Z1948,Z6148,Z1948,Z1948⟩,⟨(R u103 Z2823 103),Z7806,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3950⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z5314 u20 20),Z1330,Z1330⟩,⟨(R u109 Z2313 109),(R Z6570 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z478,Z4616,Z478,Z478⟩,⟨(R u93 Z1490 93),Z5553,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2502 49),Z6846,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3458⟩,⟨⟨(R u80 Z807 80),(R (R Z4799 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u36 Z1723 36),Z5980,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2682 49),Z7605,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3761⟩,⟨⟨(R Z1040 u88 88),(R (R Z4900 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2023 103),Z6222,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2867,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4336,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1376,(R (R Z5366 u20 20) u106 106),Z1376,Z1376⟩,⟨(R u45 Z2330 45),Z6602,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z554,Z4688,Z554,Z554⟩,⟨(R u29 Z1508 29),Z5678,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4820 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1824 36),Z6012,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2757,(R Z7737 u99 99),Z2757,Z2757⟩,Z3820⟩,⟨⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,(R u113 Z2939 113),(R (R Z4027 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4034 u8 8) u72 72),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1142 u88 88),Z5142,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6368 u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2967 u60 60)⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨Z1395,(R Z5407 u20 20),Z1395,Z1395⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z559 u76 76),Z4716,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1529 93),Z5703,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),Z7131,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3559⟩,⟨⟨(R Z907 u20 20),(R (R Z4826 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u36 Z1829 36),Z6024,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2770,Z7743,Z2770,Z2770⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R Z5204 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2211,Z6428,Z2211,Z2211⟩,Z3019⟩,⟨⟨(R Z299 u72 72),Z4456,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1425 12),(R Z5457 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2409 109),Z6678,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4766 u8 8) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1567 29),Z5748,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2574,Z7347,Z2574,Z2574⟩,Z3639⟩,⟨⟨Z967,(R (R Z4848 u8 8) u72 72),Z967,Z967⟩,⟨(R u109 Z1906 109),Z6086,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7779 u99 99),Z2787,Z2787⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z5278 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u36 Z2253 36),Z6538,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3051⟩,⟨⟨(R u65 Z441 65),(R Z4526 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z5520,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2470 80),Z6829,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3372⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4785 u8 8) u20 20) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5849 u106 106),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2616 113),(R Z7531 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩,⟨⟨Z1023,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1023,Z1023⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,(R u103 Z2833 103),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4286 u20 20) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R Z5327 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6577 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4654 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5592,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z6852 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5994 u99 99),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2714 113),Z7690,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3767⟩,⟨⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6254,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,(R u128 Z2874 128),(R (R Z4005 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4043 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R Z5158 u106 106),Z1146,Z1146⟩,⟨Z2152,Z6380,Z2152,Z2152⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z270 u8 8),Z4388,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z6636,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3263⟩,⟨⟨(R Z563 u76 76),(R (R Z4751 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5721,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),Z7207,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3585⟩,⟨⟨Z923,(R (R Z4832 u8 8) u72 72),Z923,Z923⟩,⟨(R u36 Z1833 36),Z6048,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2775,Z7749,Z2775,Z2775⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨(R Z2237 u99 99),(R Z6498 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u124 Z3028 124)⟩,⟨⟨Z340,Z4467,Z340,Z340⟩,⟨(R u124 Z1443 124),(R Z5474 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2420 109),Z6742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4770 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R Z5798 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z7363 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩,⟨⟨Z971,(R (R Z4854 u8 8) u72 72),Z971,Z971⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨Z2805,(R Z7785 u99 99),Z2805,Z2805⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4227 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R Z5294 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2274 124),Z6546,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z455,Z4552,Z455,Z455⟩,⟨(R u29 Z1483 29),Z5528,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6833,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3390⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4790 u8 8) u20 20) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2659 124),Z7543,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3735⟩,⟨⟨Z1030,(R (R Z4890 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1973,(R Z6200 u99 99),Z1973,Z1973⟩,Z2843,(R (R (R Z3988 u8 8) u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4312 u20 20),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1357,(R Z5348 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R Z6584 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z518 12),(R Z4660 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1499 93),Z5621,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4811 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u36 Z1774 36),Z6001,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2734,Z7705,Z2734,Z2734⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5079 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z2042 36),Z6268,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z2889 u88 88),(R (R Z4014 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z5164,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,(R u124 Z2987 124)⟩,⟨⟨Z290,Z4426,Z290,Z290⟩,⟨Z1409,Z5439,Z1409,Z1409⟩,⟨(R u109 Z2364 109),Z6654,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u12 Z569 12),(R (R Z4755 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,(R Z5733 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2551 113),Z7250,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z929,(R (R Z4837 u8 8) u72 72),Z929,Z929⟩,⟨(R u36 Z1837 36),(R Z6066 u99 99),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2779,Z7755,Z2779,Z2779⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4182,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1216 24),Z5226,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2241 u99 99),Z6512,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u103 Z344 103),(R Z4487 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1450,Z5480,Z1450,Z1450⟩,⟨(R u109 Z2424 109),Z6757,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4775 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),Z5805,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z7375,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3668⟩,⟨⟨Z981,(R (R (R Z4869 u8 8) u72 72) u106 106),Z981,Z981⟩,⟨Z1940,Z6138,Z1940,Z1940⟩,⟨(R u103 Z2819 103),Z7801,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4250,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z5309,Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z6554,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u12 Z471 12),Z4602,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),Z5538,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6842,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3452⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4795 u8 8) u20 20) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2669 124),Z7590,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3758⟩,⟨⟨(R Z1037 u88 88),(R (R Z4896 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2006 103),Z6212,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u24 Z2856 24),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4328,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,(R Z5359 u20 20),Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R Z6592 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨(R u29 Z1504 29),Z5654,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z6866,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4815 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u36 Z1821 36),Z6006,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2750,(R Z7734 u99 99),Z2750,Z2750⟩,Z3813⟩,⟨⟨(R u24 Z1107 24),Z5091,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2059 103),Z6280,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u113 Z2928 113),(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R Z5195 u20 20),Z1190,Z1190⟩,⟨Z2199,(R Z6416 u99 99),Z2199,Z2199⟩,Z3011⟩,⟨⟨(R Z294 u72 72),(R Z4443 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1413,(R Z5447 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6664,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1557 29),Z5738,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z7312,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z934,(R (R Z4843 u8 8) u72 72),Z934,Z934⟩,⟨(R u45 Z1879 45),Z6078,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R Z7773 u99 99),Z2783,Z2783⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4190 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5259,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u12 Z2246 12),Z6528,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3041⟩,⟨⟨(R u1 Z414 1),Z4507,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1460 u76 76),Z5508,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6772,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3335⟩,⟨⟨(R Z693 u16 16),(R (R Z4780 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1606,(R Z5839 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7514,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3677⟩,⟨⟨Z988,(R (R Z4874 u8 8) u72 72),Z988,Z988⟩,⟨Z1954,Z6150,Z1954,Z1954⟩,⟨(R u103 Z2827 103),Z7808,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4266 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R Z5318 u20 20),Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z6572 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z491,Z4618,Z491,Z491⟩,⟨(R u93 Z1491 93),Z5557,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z6848 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R u80 Z813 80),(R (R Z4800 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R u49 Z2687 49),Z7606,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3762⟩,⟨⟨(R Z1041 u88 88),(R (R Z4903 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6224,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,(R u128 Z2868 128),(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4342 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,(R Z5367 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z6604,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨Z555,Z4692,Z555,Z555⟩,⟨(R u29 Z1509 29),Z5679,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩,⟨⟨Z883,(R (R Z4821 u8 8) u72 72),Z883,Z883⟩,⟨(R u36 Z1825 36),Z6014,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2763,(R Z7738 u99 99),Z2763,Z2763⟩,Z3823⟩,⟨⟨Z1127,Z5118,Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6360,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942,(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4035 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),Z5144,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2133 u106 106),Z6374,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2968 u60 60)⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1400,(R Z5417 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2337 45),Z6630,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z560 u76 76),Z4730,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5707,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),Z7177,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨Z920,(R (R Z4827 u8 8) u72 72),Z920,Z920⟩,⟨(R u36 Z1830 36),Z6030,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2772,Z7745,Z2772,Z2772⟩,Z3843⟩⟩,⟨⟨⟨Z35,Z4146,Z35,Z35⟩,⟨(R Z1197 u88 88),(R Z5207 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,(R Z3021 u60 60)⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨(R (R Z1435 u20 20) u60 60),Z5460,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6696,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4767 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1568 29),Z5749,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,Z7351,Z2575,Z2575⟩,Z3644⟩,⟨⟨Z968,(R (R Z4850 u8 8) u72 72),Z968,Z968⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6090,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2789,(R Z7780 u99 99),Z2789,Z2789⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4207,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5279,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2255 12),Z6540,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u65 Z446 65),(R Z4527 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6830 u99 99),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3375⟩,⟨⟨Z722,(R (R (R Z4786 u8 8) u20 20) u72 72),Z722,Z722⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5852 u106 106),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R Z2626 u99 99),(R Z7532 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3722⟩,⟨⟨Z1024,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1024,Z1024⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,Z2835,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4296 u20 20),Z141,Z141⟩,⟨Z1354,(R Z5328 u20 20),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6578 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4656 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1496 93),Z5597,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z6853 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4807 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1761 u100 100),(R Z5996 u99 99),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2719 113),(R Z7697 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩,⟨⟨(R u93 Z1076 93),Z5072,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6258 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u128 Z2877 128),(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),Z5159,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z6382,Z2156,Z2156⟩,Z2979⟩,⟨⟨Z281,(R Z4396 u106 106),Z281,Z281⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z6638,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z564,(R (R (R Z4752 u8 8) u20 20) u72 72),Z564,Z564⟩,⟨(R u93 Z1534 93),Z5723,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),Z7240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨Z924,(R (R Z4833 u8 8) u72 72),Z924,Z924⟩,⟨(R u36 Z1834 36),Z6050,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2776,Z7751,Z2776,Z2776⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),Z5218,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2238,(R Z6500 u99 99),Z2238,Z2238⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z341 103),Z4470,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1444,Z5476,Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z6748,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4771 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R Z5800 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R Z7364 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩,⟨⟨Z972,(R (R Z4855 u8 8) u72 72),Z972,Z972⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R Z2810 u39 39),Z7797,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4235,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z5296 u106 106),Z1304,Z1304⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6548,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,(R u124 Z3086 124)⟩,⟨⟨Z459,(R Z4595 u106 106),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5530,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u128 Z2478 128),(R Z6839 u99 99),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3410⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2663 124),Z7544,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3737⟩,⟨⟨Z1031,(R (R Z4892 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1974,Z6206,Z1974,Z1974⟩,(R u24 Z2844 24),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4314,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1358,(R Z5350 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R Z6586 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z519 12),(R Z4666 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),Z5623,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4812 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),Z6002,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2742,Z7706,Z2742,Z2742⟩,Z3794⟩,⟨⟨Z1091,(R Z5082 u20 20),Z1091,Z1091⟩,⟨Z2044,Z6272,Z2044,Z2044⟩,Z2893,(R (R Z4015 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),(R Z5176 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,Z2990⟩,⟨⟨Z291,Z4427,Z291,Z291⟩,⟨Z1410,Z5441,Z1410,Z1410⟩,⟨(R u109 Z2365 109),Z6656,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u12 Z573 12),(R (R Z4756 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1554 29),(R Z5734 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R Z7258 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z931,(R (R Z4838 u8 8) u72 72),Z931,Z931⟩,⟨(R u36 Z1838 36),(R Z6068 u99 99),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2780,(R Z7769 u99 99),Z2780,Z2780⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4184,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5238,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2242,Z6514,Z2242,Z2242⟩,(R u124 Z3034 124)⟩,⟨⟨(R u103 Z345 103),(R Z4488 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u124 Z1452 124),(R Z5493 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5806,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z7377,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3670⟩,⟨⟨Z983,(R (R Z4870 u8 8) u72 72),Z983,Z983⟩,⟨Z1943,Z6144,Z1943,Z1943⟩,⟨Z2820,Z7803,Z2820,Z2820⟩,(R (R Z3894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4251,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z5312,Z1323,Z1323⟩,⟨(R u45 Z2303 45),Z6558,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u12 Z472 12),Z4604,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),Z5540,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z6843,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3454⟩,⟨⟨Z776,(R (R (R Z4797 u8 8) u20 20) u72 72),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5976,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2672 124),(R Z7597 u99 99),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3759⟩,⟨⟨(R Z1038 u88 88),(R (R Z4897 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2011 103),Z6214,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u24 Z2859 24),(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4333,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,(R Z5361 u20 20),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R Z6594 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z550,Z4680,Z550,Z550⟩,⟨(R u29 Z1506 29),Z5674,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6867,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4817 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1822 36),Z6008,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2752,(R Z7735 u99 99),Z2752,Z2752⟩,Z3816⟩,⟨⟨(R u24 Z1108 24),Z5093,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2070,Z6286,Z2070,Z2070⟩,(R u113 Z2933 113),(R (R (R Z4024 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z5196 u20 20),Z1191,Z1191⟩,⟨Z2206,Z6418,Z2206,Z2206⟩,Z3012⟩,⟨⟨(R Z295 u72 72),Z4446,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1414,Z5448,Z1414,Z1414⟩,⟨(R u45 Z2394 45),Z6666,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u12 Z580 12),(R (R Z4762 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R Z7344 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z936,(R (R Z4844 u8 8) u72 72),Z936,Z936⟩,⟨(R u45 Z1880 45),Z6080,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2784,(R Z7774 u99 99),Z2784,Z2784⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R Z5261 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u36 Z2247 36),(R Z6533 u99 99),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3043⟩,⟨⟨Z429,Z4508,Z429,Z429⟩,⟨(R u29 Z1468 29),Z5512,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6798,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R Z694 u16 16),(R (R Z4782 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u24 Z1617 24),(R Z5841 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2605 113),(R Z7522 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z1017,(R (R Z4875 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1962,Z6172,Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7818,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4270 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z5321 u20 20),Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R Z6573 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z502,(R Z4650 u106 106),Z502,Z502⟩,⟨(R u93 Z1492 93),(R Z5568 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z6849 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R u80 Z819 80),(R (R Z4801 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1730,Z5988,Z1730,Z1730⟩,⟨(R u49 Z2693 49),Z7607,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3763⟩,⟨⟨Z1042,(R Z5057 u20 20),Z1042,Z1042⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6238,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z2869,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4343 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,(R Z5388 u20 20),Z1381,Z1381⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z556,Z4702,Z556,Z556⟩,⟨(R u29 Z1510 29),(R Z5689 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨(R Z904 u20 20),(R (R Z4822 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u36 Z1826 36),Z6016,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2764,(R Z7739 u99 99),Z2764,Z2764⟩,Z3825⟩,⟨⟨Z1128,Z5123,Z1128,Z1128⟩,⟨(R u45 Z2090 45),Z6362,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2946,(R (R Z4030 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),Z5146,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2144,Z6376,Z2144,Z2144⟩,(R Z2970 u60 60)⟩,⟨⟨Z267,Z4368,Z267,Z267⟩,⟨Z1401,Z5418,Z1401,Z1401⟩,⟨(R u45 Z2338 45),Z6632,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3237⟩,⟨⟨(R Z561 u76 76),Z4731,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5718 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z7180,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨Z921,(R (R Z4829 u8 8) u72 72),Z921,Z921⟩,⟨(R u36 Z1831 36),Z6034,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2773,Z7746,Z2773,Z2773⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),Z5213,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,Z6494,Z2225,Z2225⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4463,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1440,Z5462,Z1440,Z1440⟩,⟨(R u109 Z2411 109),Z6738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4768 u8 8) u20 20) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1569 29),Z5752,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z7355,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3645⟩,⟨⟨Z969,(R (R (R Z4852 u8 8) u72 72) u106 106),Z969,Z969⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6094,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,(R Z7782 u99 99),Z2796,Z2796⟩,Z3879⟩⟩,⟨⟨⟨Z87,Z4218,Z87,Z87⟩,⟨(R u93 Z1292 93),Z5281,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6542,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z447 65),Z4530,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z5526,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2474 80),Z6831,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3384⟩,⟨⟨Z724,(R (R (R Z4787 u8 8) u20 20) u72 72),Z724,Z724⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨Z2628,Z7539,Z2628,Z2628⟩,Z3724⟩,⟨⟨Z1025,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1025,Z1025⟩,⟨Z1971,Z6194,Z1971,Z1971⟩,Z2840,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4306 u20 20),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1355,(R Z5340 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z6580 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z512,(R Z4658 u106 106),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5599,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z6856,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4808 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5998,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2720 113),(R Z7698 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3771⟩,⟨⟨(R u93 Z1077 93),(R Z5076 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R Z6260 u99 99),Z2030,Z2030⟩,(R u128 Z2880 128),(R (R Z4007 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4047 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5161,Z1148,Z1148⟩,⟨Z2157,Z6384,Z2157,Z2157⟩,(R u124 Z2983 124)⟩,⟨⟨Z282,Z4420,Z282,Z282⟩,⟨Z1407,(R Z5436 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2359 109),Z6640,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z4753 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5724,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z7241,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3591⟩,⟨⟨Z926,(R (R Z4834 u8 8) u72 72),Z926,Z926⟩,⟨(R u36 Z1835 36),Z6058,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2777,Z7752,Z2777,Z2777⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4171,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1205 24),Z5221,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2239 u99 99),Z6506,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u103 Z342 103),Z4471,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u124 Z1446 124),Z5477,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6753,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4772 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5801 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z7370,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3661⟩,⟨⟨Z979,(R (R Z4857 u8 8) u72 72),Z979,Z979⟩,⟨Z1936,(R Z6134 u99 99),Z1936,Z1936⟩,⟨(R u103 Z2816 103),Z7798,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4246,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R Z5297 u106 106),Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z6550,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u12 Z460 12),(R Z4596 u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2479 80),Z6840,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3434⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4793 u8 8) u20 20) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5962,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2665 124),(R Z7588 u99 99),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3741⟩,⟨⟨Z1035,(R (R Z4893 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1975,Z6208,Z1975,Z1975⟩,(R u24 Z2847 24),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4316,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1359,(R Z5351 u20 20),Z1359,Z1359⟩,⟨(R u109 Z2324 109),(R Z6588 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z522 12),(R Z4668 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),Z5624,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z6864,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4813 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u36 Z1819 36),Z6003,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2748,Z7716,Z2748,Z2748⟩,Z3800⟩,⟨⟨Z1095,(R Z5087 u20 20),Z1095,Z1095⟩,⟨(R u36 Z2047 36),Z6274,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u49 Z2895 49),(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R Z5193 u20 20),Z1186,Z1186⟩,⟨Z2197,Z6410,Z2197,Z2197⟩,(R Z2997 u106 106)⟩,⟨⟨Z292,Z4433,Z292,Z292⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u12 Z574 12),(R (R Z4757 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1555 29),(R Z5736 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),Z7265,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z932,(R (R Z4840 u8 8) u72 72),Z932,Z932⟩,⟨(R u36 Z1840 36),Z6070,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2781,(R Z7770 u99 99),Z2781,Z2781⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4186,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5249,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z346 103),Z4500,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u124 Z1454 124),Z5495,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2456 u64 64),(R Z6770 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4778 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5812,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z7386,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3672⟩,⟨⟨Z985,(R (R Z4871 u8 8) u72 72),Z985,Z985⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨(R u103 Z2821 103),Z7805,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4254 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z5313 u20 20),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6560,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u12 Z475 12),Z4608,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),(R Z5552 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),Z6844,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3456⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4798 u8 8) u20 20) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R Z2677 u100 100),(R Z7598 u99 99),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3760⟩,⟨⟨Z1039,(R (R Z4899 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u103 Z2013 103),Z6218,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2861 u64 64),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4334,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1370,(R Z5362 u20 20),Z1370,Z1370⟩,⟨Z2329,(R Z6596 u99 99),Z2329,Z2329⟩,(R Z3181 u64 64)⟩,⟨⟨Z551,Z4686,Z551,Z551⟩,⟨(R u29 Z1507 29),Z5676,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1823 36),Z6010,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2754,(R Z7736 u99 99),Z2754,Z2754⟩,Z3818⟩,⟨⟨(R u24 Z1111 24),Z5104,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6350,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u113 Z2934 113),(R (R Z4025 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z5199 u20 20),Z1193,Z1193⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,Z3016⟩,⟨⟨(R Z296 u72 72),Z4450,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1416 12),Z5453,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2395 45),Z6668,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u12 Z581 12),(R (R Z4763 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z7345,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R Z959 u20 20),(R (R Z4845 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1894 u39 39),Z6082,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2785,(R Z7776 u99 99),Z2785,Z2785⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1278,Z5264,Z1278,Z1278⟩,⟨(R u12 Z2249 12),(R Z6534 u99 99),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3044⟩,⟨⟨(R u65 Z434 65),Z4511,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),(R Z5514 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6799,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R Z695 u16 16),(R (R Z4783 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5842 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z7523,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨Z1018,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1018,Z1018⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R u103 Z2830 103),Z7821,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4272 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,(R Z5323 u20 20),Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R Z6574 u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4651 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),(R Z5570 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z6850 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4802 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1737,Z5990,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R Z7688 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩,⟨⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6240,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,(R u128 Z2871 128),(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4344 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z5397 u20 20) u106 106),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6608,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨Z557,Z4703,Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z5691 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z7011,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩,⟨⟨(R Z905 u20 20),(R (R Z4824 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u36 Z1827 36),Z6020,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2768,Z7741,Z2768,Z2768⟩,Z3829⟩,⟨⟨Z1139,Z5129,Z1139,Z1139⟩,⟨(R u109 Z2121 109),Z6364,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2952,(R (R Z4031 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26872 ok26872)
