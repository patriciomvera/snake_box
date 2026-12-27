import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s30153 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1117010363385823299) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9298077843139431333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1071947981182058534) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 1116978477548462108) (lf 1071971072872398904) (lf 9597722763)) (node (lf 7717969971) (lf 1134992876326420508) (lf 7717969971) (lf 7717969971)) (node (lf 5839151175) (lf 1116992771199664182) (lf 5839151175) (lf 5839151175)) (node (lf 112434676557187077582389332) (lf 8707601867903835865096) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 123151745351710) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1008923970718318664) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 8707601870102859120652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368227) (lf 1008911876090257472) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 954857684640268332) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 747682759421771784) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 7305793436785970806798) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3342697) (lf 7231916401692590342182) (lf 1089541)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9150666020136072118318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 1044942876092203076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 81000834017453136196747268) (lf 112161125400606) (lf 1044949476047650886) (lf 81000834017453136196747268)) (node (lf 101716973740197) (lf 864785690750451742) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272597) (lf 9298122883533751631926) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461525) (lf 7305739390291907379208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100065692762246) (lf 1116988376039227438) (lf 100065692762246) (lf 100065692762246)) (node (lf 499755) (lf 138546787237918) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 9150548943038434689100) (lf 1843423) (lf 1843423)) (node (lf 139104060407996) (lf 7305739392490930634764) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10846928735012479320070) (lf 117658683621448) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 1135001672419491884) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 792718755963994124) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 6493929535256949604372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8707908129171172032550) (lf 13221601413)) (node (lf 131403384971407) (lf 7895981168451274506268) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353741) (lf 1080962874132201524) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 6493884492663606050824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43433863667727) (lf 136347495456798) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 1008901980485435422) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 8855355995265201438784) (lf 778333) (lf 778333)) (node (lf 16712130803) (lf 1098992667415445512) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261038683465875464) (lf 1135006073083625524) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466523) (lf 6715398563727063498796) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1135024762163740750) (lf 1990885) (lf 1990885)) (node (lf 8121098305) (lf 9076861010750892507148) (lf 8121098305) (lf 8121098305))) (node (node (lf 11879637129) (lf 1080976071694614604) (lf 11879637129) (lf 11879637129)) (node (lf 1026932878448541828) (lf 7084360467899201519662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 792718756098211854) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 8560181044298291658772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 9002902917461288992816) (lf 10134560903)) (node (lf 7583703085) (lf 9150395794262824747036) (lf 7583703085) (lf 7583703085)) (node (lf 7852433429) (lf 8855446060660679245876) (lf 7852433429) (lf 7852433429)) (node (lf 1085497268139327664) (lf 6493920521460625080328) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 82814444134824463330082835) (lf 954857689941966892) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 963870381587218462) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 112155421147208) (lf 1728715) (lf 1728715)) (node (lf 8121147509) (lf 7305577262904345001996) (lf 8121147509) (lf 8121147509))) (node (node (lf 14832345229) (lf 1135007172595253302) (lf 14832345229) (lf 14832345229)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 8781397854696597929998) (lf 3408145) (lf 3408145))) (node (node (lf 1044931881714614408) (lf 138549404860494) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 738675561106538518) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 7231952421693516349462) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 9076590807967389319204) (lf 1335429)) (node (lf 130303739125925) (lf 1080987066810892384) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 1080959575597367342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 882802294390292528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 107213926793246) (lf 8560181070686570725444) (lf 13624270987)) (node (lf 12282388627) (lf 9150503880653881835548) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 8855355989767643299894) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 7231871349203642138632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954862087519248530) (lf 918841538044854318) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 112155421147166) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1117015860944044104) (lf 14832803997) (lf 14832803997)) (node (lf 136905708437688) (lf 7231871351402665394188) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10773348927599370608674) (lf 1116998271643877440) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564847) (lf 1116987273641525292) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 891797947497889800) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 9002893891570336563214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 7305739406784581795878) (lf 4630585349)) (node (lf 61026184060967) (lf 774704900767727644) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 819754093060210740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 116559171977246) (lf 8707908146763358076998) (lf 112711552835717)) (node (lf 103916265447573) (lf 954857684640038942) (lf 103916265447573) (lf 103916265447573)) (node (lf 794711) (lf 9150666024534118629430) (lf 794711) (lf 794711)) (node (lf 9298276040563618513108) (lf 936856483759947784) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117659959222406) (lf 1135002771931029550) (lf 117659959222406) (lf 117659959222406)) (node (lf 1007679) (lf 1117009263874179102) (lf 1007679) (lf 1007679)) (node (lf 15101321425) (lf 9298167931624653324364) (lf 15101321425) (lf 15101321425)) (node (lf 16510730462) (lf 936856484028383244) (lf 16510730462) (lf 16510730462))) (node (node (lf 88859811120685952352403462) (lf 131952334995528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 9150539918246993887276) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 114359612309516) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 936838892378947604) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 936849889374437424) (lf 7231862348606289805445)) (node (lf 8781442908838841073806) (lf 783712101901647900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16107962577) (lf 7896125296833490157620) (lf 16107962577) (lf 16107962577)) (node (lf 132507192107241) (lf 8707493781512778776584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11678113930) (lf 783720904101576748) (lf 11678113930) (lf 11678113930)) (node (lf 30239992635415) (lf 98960878764062) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 1080969471202017344) (lf 1007711) (lf 1007711)) (node (lf 16712130775) (lf 5534662810227242549260) (lf 16712130775) (lf 16712130775))) (node (node (lf 221203) (lf 100066497511478) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 783720898397323308) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1117024657037197390) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 6493929531958414721038) (lf 3162371) (lf 3162371))) (node (node (lf 15637733513) (lf 116559171977294) (lf 15637733513) (lf 15637733513)) (node (lf 47834058006599) (lf 8855247898978539700270) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 891797947900542990) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 1098992668220751892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 1071971072335527984) (lf 11208351879)) (node (lf 106114751783085) (lf 9150404801462079504412) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 9298239976024551850036) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1135007169977434142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1135019264605519944) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 6124994649384040972300) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551960965571011592206) (lf 105557948653632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 8855256905078282829868) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 9298240000213807661152) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 936845489046159374) (lf 3391763) (lf 3391763))) (node (node (lf 1400875) (lf 1008922871206674499) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 9150449847353957941294) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 882790749182656534) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375437) (lf 8560172038198548529174) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 936857585150640164) (lf 1335431)) (node (lf 130304812884133) (lf 1117015860944044099) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9150539919346505515054) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1062946279485440048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3020005387) (lf 100066497314846) (lf 1044949475913433156) (lf 3020005387)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1080963973643878454) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 6789194527430081380360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 954858784151855150) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1080976068271767582) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1135043453861691464) (lf 1826911) (lf 1826911)) (node (lf 1007731) (lf 6789194529629104635916) (lf 1007731) (lf 1007731))) (node (node (lf 12148121765) (lf 1135012667535679552) (lf 12148121765) (lf 12148121765)) (node (lf 12953575609) (lf 8265060173910305767468) (lf 12953575609) (lf 12953575609)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 1062963870799069198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 8707745999584586399782) (lf 4630683653)) (node (lf 61026049777679) (lf 954848888546902044) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 9150404814656219037748) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080995317913796782) (lf 129756331991148) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891447050372) (lf 123151745048606) (lf 1099008065410072684) (lf 918828891447050372)) (node (lf 134702859460757) (lf 810743593928343582) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967253) (lf 105558351347776) (lf 8120967253) (lf 8120967253)) (node (lf 9298262528114529304756) (lf 9002893888271801679880) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188437) (lf 98966985834548) (lf 188437) (lf 188437)) (node (lf 1564861) (lf 1117010363385823262) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 963886874261880910) (lf 876645) (lf 876645)) (node (lf 135255903944894) (lf 8560181039900245147660) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12282290311) (lf 136352529055816) (lf 12282290311) (lf 12282290311)) (node (lf 97926090784102505085681668) (lf 9150548925446248644652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1071941932861472780) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 936845489448812564) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 936856486444302384) (lf 4764803079)) (node (lf 1450033) (lf 8264925057125391384604) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1080962874132250676) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 6789041405042750504968) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288457229) (lf 878307491996762156) (lf 3288457229) (lf 3288457229)) (node (lf 93696104703966975552176150) (lf 1080962874132037662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 9150548936441364922432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775308983) (lf 7305550241306580729868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 963870381587324982) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 9150368781461153497132) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 9150548947436481200212) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 936831195394785294) (lf 3293443) (lf 3293443))) (node (node (lf 15637880997) (lf 123151745400899) (lf 15637880997) (lf 15637880997)) (node (lf 127008023044231) (lf 7527091332868290822190) (lf 127008023044231) (lf 127008023044231)) (node (lf 109412288176133265261412394) (lf 1071941932995690510) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440961) (lf 6789140491931134230550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 918820090991370268) (lf 936856486981173304) (lf 13356032135)) (node (lf 132504104607919) (lf 9150449837458353291292) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704470204565) (lf 7896071254737473241142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 7305586267904576503816) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 1116987276527599660) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 963875879145439262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 131948912164936) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 936831195260567564) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075613) (lf 105564055650368) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 96767426125872) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 9002803819577788989454) (lf 3440925) (lf 3440925))) (node (node (lf 15772000427) (lf 1117009263874179139) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1008901980485648430) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630434348) (lf 882795697320525860) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3539277) (lf 1044949472826425366) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1071971071530221604) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1135030264486920288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 9298122879135705120814) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 882806692436803640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020136461) (lf 107215269134366) (lf 1107999870696734788) (lf 3020136461)) (node (lf 64324987297813) (lf 9150666010240467468316) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 9150539923744552026166) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028021) (lf 8707655911099364409352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691175943) (lf 1008901980485607470) (lf 3691175943) (lf 3691175943)) (node (lf 16711688377) (lf 117653516173342) (lf 16711688377) (lf 16711688377)) (node (lf 6376054863) (lf 7896161338824648720460) (lf 6376054863) (lf 6376054863)) (node (lf 114852565098911132447113276) (lf 8560081960708442816524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113556504708) (lf 5235081283) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 963864884029276204) (lf 12953526449) (lf 12953526449)) (node (lf 6912794663) (lf 698139315498287116) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 8707908115977032499214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 9002902911963730853926) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 7084324429206577840156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920480632667160590) (lf 9150449850652492824628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211049) (lf 5239505895649074839560) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 131952334995486) (lf 9076870070726705397868) (lf 1171471)) (node (lf 9002857885867424759956) (lf 918829986595848222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 991317) (lf 1080969471201968192) (lf 991317) (lf 991317)) (node (lf 65428660084791) (lf 9002902895471056437256) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3825377289) (lf 1008905279020490804) (lf 3825377289) (lf 3825377289)) (node (lf 1564851) (lf 1135030259721961502) (lf 1564851) (lf 1564851)) (node (lf 876611) (lf 1135023662652096590) (lf 876611) (lf 876611)) (node (lf 8389533793) (lf 1062963870664851468) (lf 8389533793) (lf 8389533793))) (node (node (lf 12416508069) (lf 112155421147203) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 9298167914032467279916) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004680) (lf 698140415144149006) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522869) (lf 7305793440084505690132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617434119) (lf 85766403506204) (lf 936857585955946544) (lf 2617434119)) (node (lf 4362477615) (lf 810733699665920028) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 8265105214304626065460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506789224625) (lf 8559928836122088685576) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 149534520999944) (lf 918828892922937388) (lf 149534520999944) (lf 149534520999944)) (node (lf 101717107859607) (lf 100060390408222) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 9298167925027583557696) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606860) (lf 1080963973643788342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 9298276022413756923988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 9076473702282449567758) (lf 3514795) (lf 3514795))) (node (node (lf 15637815433) (lf 131954482479182) (lf 15637815433) (lf 15637815433)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 828747553519894548) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 936845489583030294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9195012228) (lf 954848888547205148) (lf 8560181064089500958776) (lf 9195012228)) (node (lf 16174817457) (lf 963856087936204828) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 100060793208886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 6125057697579801018376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 810743601377476654) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 112155286896670) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241755165) (lf 1008922871206674504) (lf 6241755165) (lf 6241755165)) (node (lf 991289) (lf 7231862344203410636812) (lf 991289) (lf 991289))) (node (node (lf 15033958556) (lf 954868679756505152) (lf 15033958556) (lf 15033958556)) (node (lf 4228309039) (lf 9150449846254446313516) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 698136016694919176) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8560117990604973473806) (lf 3359007) (lf 3359007))) (node (node (lf 1417261) (lf 1080981569252753494) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 7822338317239982850094) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 792724804284579878) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539279) (lf 7305658340891777351716) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 936845490522554404) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1135024764781297750) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285601153092) (lf 954858784151945262) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091597) (lf 828759092217905179) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 1134996726765027356) (lf 1098992670636671032) (lf 11476770955)) (node (lf 12282405043) (lf 7822338307344378200092) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 1135007169977581622) (lf 7986667591) (lf 7986667591)) (node (lf 112434676557187077582258228) (lf 9002749773083725561864) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283269) (lf 95662344003630) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 131948912115742) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101304989) (lf 1080981565829988424) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 9002749775282748817420) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 963864884029227052) (lf 1581247) (lf 1581247)) (node (lf 9003074085041038983332) (lf 792718755695558664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 936856484162600974) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3539307) (lf 7305703377987562766374) (lf 872488965)) (node (lf 26941189349415) (lf 1135039055815114819) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 9298239972726016966702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194347) (lf 1062957274601717828) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 112155286855710) (lf 1062963874557165638) (lf 95118293049483)) (node (lf 101716973740181) (lf 94562832187422) (lf 101716973740181) (lf 101716973740181)) (node (lf 712789) (lf 8855446061760190873654) (lf 712789) (lf 712789)) (node (lf 139104664461493) (lf 936849886690082824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117657878806662) (lf 1116988373153112110) (lf 117657878806662) (lf 117657878806662)) (node (lf 1007677) (lf 963886874261880862) (lf 1007677) (lf 1007677)) (node (lf 1827031) (lf 9298122895628379537484) (lf 1827031) (lf 1827031)) (node (lf 1139544861982818492) (lf 936849886958518284) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10847144912193109418018) (lf 117660831105096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527)) (node (lf 3359023) (lf 6789077440436839301140) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 9076861025044543668262) (lf 11074183301)) (node (lf 131403384938639) (lf 8264916049926136627228) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097868) (lf 1116991671688036404) (lf 15034097868) (lf 15034097868)) (node (lf 7584194609) (lf 7305541231908302716936) (lf 7584194609) (lf 7584194609))) (node (node (lf 95667109314694) (lf 136352529055774) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 1080959575597105182) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 9150503900445091135552) (lf 761931) (lf 761931)) (node (lf 136905775538391) (lf 8707908112678497615880) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269787) (lf 864791194952532022) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1080987063388209230) (lf 1876163) (lf 1876163)) (node (lf 8120967233) (lf 936830095883141134) (lf 8120967233) (lf 8120967233))) (node (node (lf 15637815463) (lf 1080976068271767619) (lf 15637815463) (lf 15637815463)) (node (lf 1026937276495052932) (lf 7527082325669036064814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 828747553117241358) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 8707754996888236507156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 819740898585133084) (lf 9076689893756261417008) (lf 11208302727)) (node (lf 7583834161) (lf 819740898920677404) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 9150593965840568942644) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 6789068426640514777096) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1008906378532012062) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 954875276826345544) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 936830095748923404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572181645) (lf 1135007169977540662) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 819749695013699628) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 9298239994716249522262) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 6789194530728616263694) (lf 3457297) (lf 3457297))) (node (node (lf 1044936279761125512) (lf 138546787237955) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047028807) (lf 7896071250339426730030) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930637) (lf 747680004065943574) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 936849887629606934) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 936849888569131044) (lf 1597573)) (node (lf 130303739125901) (lf 1080987063388209219) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1116988373153202222) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 891809493645049904) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 95668450738206) (lf 8707755023276515573828) (lf 13624500363)) (node (lf 16308953267) (lf 9298077833243826683932) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 9150503894947532996662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320661) (lf 936839991085285384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087049461892) (lf 95668451000366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 954875276826345502) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1135030259721961544) (lf 16980353229) (lf 16980353229)) (node (lf 136905708339384) (lf 7305658327697637818380) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10773348923200854310916) (lf 1116998268757762112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 1135001672419442732) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 114359612276744) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 936857583674245134) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 936849888703348774) (lf 2483134469)) (node (lf 61026184060943) (lf 783712100156686364) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556295) (lf 7896026217641687826484) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 1062958374113345606) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 116553870237726) (lf 9003074066341757288518) (lf 112711552966797)) (node (lf 134702859493557) (lf 963864884028997662) (lf 134702859493557) (lf 134702859493557)) (node (lf 712777) (lf 9298239977124063477814) (lf 712777) (lf 712777)) (node (lf 9298276040563618513076) (lf 8560172030501967134728) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870385950048390) (lf 1135014320159031342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 1135023662652096542) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 9150666036628746534988) (lf 15101305041) (lf 15101305041)) (node (lf 16510730430) (lf 8560172032700990390284) (lf 16510730430) (lf 16510730430))) (node (node (lf 12282355879) (lf 131948912115779) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 9298113870836938735660) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1044920335097200652) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 9002758786880050085908) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8707691961886615994416) (lf 1105927)) (node (lf 8781505959783715651726) (lf 7527055294175667142684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430988) (lf 8855355988668131672116) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107217) (lf 9076428662987640897544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11678113926) (lf 878297596391964716) (lf 11678113926) (lf 11678113926)) (node (lf 65424633159703) (lf 954862082686615582) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 1116998268757852224) (lf 778267) (lf 778267)) (node (lf 16712130743) (lf 6051171644292049518604) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286299) (lf 100060793167926) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1135043453861691470) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 6789077437138304417806) (lf 3187075) (lf 3187075))) (node (node (lf 11879620745) (lf 116553870327875) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 9150395804158429397038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081641) (lf 114359612325902) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 89620667236380) (lf 1098992670099800112) (lf 13355835527)) (node (lf 132503030849709) (lf 864776895194464284) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470319253) (lf 9298276004821570879540) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 6493929528659879837704) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 105557948629022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 116553870327880) (lf 6510321741) (lf 6510321741)) (node (lf 8121131113) (lf 6493929530858903093260) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777399830) (lf 107215269199936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 9150404810258172526636) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 9298276029010826690656) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8560081961807954444302) (lf 3424537) (lf 3424537))) (node (node (lf 3154485291) (lf 1008922877850550356) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 918829986596061230) (lf 4899512329) (lf 4899512329)) (node (lf 110016824881924623630630988) (lf 1062934734277804054) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391821) (lf 8707745990788493377558) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 8707755005684329529380) (lf 1597575)) (node (lf 130303739076749) (lf 1117015865977405536) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8265105211006091182126) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 1071953478740197424) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888523) (lf 100060054863902) (lf 1062963874422947908) (lf 24740957888523)) (node (lf 64324987412517) (lf 8855401011470265925660) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068439) (lf 1116992771199713334) (lf 135804653068439) (lf 135804653068439)) (node (lf 134706483601589) (lf 7231916385199915925512) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563219) (lf 963865988708352046) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 1117004865827602462) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 963882476215320652) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 7231916387398939181068) (lf 1007723) (lf 1007723))) (node (node (lf 11611185285) (lf 112155286896707) (lf 11611185285) (lf 11611185285)) (node (lf 12953575601) (lf 8855355984270085161004) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 1098963530357309448) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 1071971070053826574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 9002893904764476096550) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 963856087935860764) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197523471) (lf 864790089333997620) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 130855843618926) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707914) (lf 123156241842206) (lf 1108015264664830060) (lf 918828892453707914)) (node (lf 134702322458773) (lf 819750793317302302) (lf 134702322458773) (lf 134702322458773)) (node (lf 794709) (lf 954868679756546112) (lf 794709) (lf 794709)) (node (lf 9298276040562678857908) (lf 936857583271591944) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3825393673) (lf 107214463893556) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 1135024762163740702) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 1008922871206674510) (lf 942181) (lf 942181)) (node (lf 8389599345) (lf 8707754992490189996044) (lf 8389599345) (lf 8389599345))) (node (node (lf 15503646887) (lf 138546787188803) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 9298122878036193493036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820872) (lf 1098963530625744908) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391797) (lf 9002803822876323872788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3178881) (lf 8560172052492199690288) (lf 1543626759)) (node (lf 35737416622125) (lf 8855220867485170778140) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309199059) (lf 1116991671688085556) (lf 16309199059) (lf 16309199059)) (node (lf 132507191877809) (lf 7231763262812585050120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288457225) (lf 94562832187427) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407757334) (lf 1116991671687872542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 9298122889031309770816) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 936826797213990924) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020865789331144716) (lf 1008906378532118582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 8855446078252865290324) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8559964868217642598414) (lf 3350935) (lf 3350935))) (node (node (lf 15637717129) (lf 123158389325902) (lf 15637717129) (lf 15637717129)) (node (lf 126458200121538) (lf 819750794927980590) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 698140415546802196) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 936838892513165334) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 918841536836894748) (lf 8560172056890246201400) (lf 1122313)) (node (lf 12953460909) (lf 918820090991411228) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 8855301946572114755638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1108019665060905138) (lf 936831194992132104) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3557007381) (lf 1116987273641484332) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 1080969471201902622) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 136347495546952) (lf 8389369941) (lf 8389369941)) (node (lf 8121131065) (lf 8559964867118130970636) (lf 8121131065) (lf 8121131065))) (node (node (lf 1573020) (lf 105558351306816) (lf 1573020) (lf 1573020)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 129752774959212) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 7231952417295469838350) (lf 3473693) (lf 3473693))) (node (node (lf 11745452171) (lf 1135023662652096579) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1080959575597318190) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623227781164) (lf 891802896575283236) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359055) (lf 1062963871335940118) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1098992669294493732) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1117024659922944112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 8855446057362144362542) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 1062950677531951160) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167620109) (lf 10939334686) (lf 8707908145663846449220) (lf 5167620109)) (node (lf 93089501971846011145191444) (lf 9298239962830412316700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 8265105215404137693238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205973) (lf 8781442887394336833544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 123151745400862) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376054815) (lf 8855392030659290234956) (lf 6376054815) (lf 6376054815)) (node (lf 139104597410012) (lf 8707655913298387664908) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1368103) (lf 13086867528) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 1008900880974069804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 698140415009931276) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 8781695092272004923406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3277175) (lf 1062963872409681958) (lf 13221568645)) (node (lf 97318524477583) (lf 774704902646890524) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879339945998) (lf 918833285130944564) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856913457) (lf 5460866824533992112136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3154370575) (lf 131948912074782) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 95662746484766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794697) (lf 1116998268757803072) (lf 794697) (lf 794697)) (node (lf 13798705064518622036022) (lf 1044949471886901256) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 172041) (lf 1080962877555081268) (lf 172041) (lf 172041)) (node (lf 1564843) (lf 1117024657037197342) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1008923970718318670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533761) (lf 8707908114877520871436) (lf 8389533761) (lf 8389533761))) (node (node (lf 11208532105) (lf 954875282128011340) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 9150666019036560490540) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044872) (lf 738675560569667598) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359031) (lf 936856484565254164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 774708756574732316) (lf 8560181059691454447664) (lf 4764917767)) (node (lf 7583703087) (lf 7527082315773431414812) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 8855401024664405458996) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 8707502788712033533960) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 149536802717708) (lf 918841537910636588) (lf 149536802717708) (lf 149536802717708)) (node (lf 135802102669479) (lf 918834384642424862) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 9150666030031676768320) (lf 1827027) (lf 1827027)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 1080971125167358006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 8855446079352376918102) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 936838891976294414) (lf 3547567) (lf 3547567))) (node (node (lf 15637880969) (lf 136350381572174) (lf 15637880969) (lf 15637880969)) (node (lf 1035945575395639430) (lf 9150404811357684154414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 882790749048438804) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 8707655918795945803798) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 963856087936163868) (lf 8707755016679445807160) (lf 1138699)) (node (lf 1080969475564880044) (lf 1008892084880998428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 963870381587365942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 6493992579054663139336) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543159) (lf 5235081246) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 1080980466318344264) (lf 8389369885) (lf 8389369885)) (node (lf 8121032761) (lf 7305649320498383061004) (lf 8121032761) (lf 8121032761))) (node (node (lf 303139) (lf 963875884313002048) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9298023798844391161900) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 698139315229851656) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8781478919489890746382) (lf 3408159) (lf 3408159))) (node (node (lf 26941055082509) (lf 1080981565829988419) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 7896125293534955274286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 891803996086911014) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539285) (lf 936839992964333604) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 8560081973902582349860) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 1135024762163740739) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249052438445024641036) (lf 963865983540903982) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091565) (lf 828759098861748272) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 1134992876326379548) (lf 9076861034940148318264) (lf 13624254603)) (node (lf 12148170899) (lf 7896125283639350624284) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 7896125297933001785398) (lf 5839052823) (lf 5839052823)) (node (lf 112434528969722038816768052) (lf 6494001586253917896712) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 107214061240366) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 136347495497758) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 1117010363385823304) (lf 14832804045) (lf 14832804045)) (node (lf 136905708437736) (lf 9076536751577721241612) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1466531) (lf 1080969471201927232) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 1008900880974020652) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 828747552714588168) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560172033800502018062) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 936845490656772134) (lf 1409359877)) (node (lf 26941189349391) (lf 1135043456478969976) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 9298276001523035996206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 1071964473856475204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835723) (lf 10939383838) (lf 1071971073811923014) (lf 112711552835723)) (node (lf 134702591025331) (lf 918828887084204062) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510272585) (lf 9150593966940080570422) (lf 6510272585) (lf 6510272585)) (node (lf 139104664330421) (lf 8707691939896383438856) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117659959222418) (lf 1116999921649516590) (lf 117659959222418) (lf 117659959222418)) (node (lf 516147) (lf 1008922871206674462) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 16577847519) (lf 8560117989505461846028) (lf 16577847519) (lf 16577847519))) (node (node (lf 10847144907794593103878) (lf 123151745351747) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 882790748511567884) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 936831195797438484) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 7231952435987167510576) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 9150359765465805717532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16107839692) (lf 1135006070465953844) (lf 16107839692) (lf 16107839692)) (node (lf 7584161841) (lf 936825697433911304) (lf 7584161841) (lf 7584161841))) (node (node (lf 9597698182) (lf 138549404860446) (lf 9597698182) (lf 9597698182)) (node (lf 31339772698647) (lf 1116988373152940062) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 954868679756595264) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 9003074032256896827400) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 237595) (lf 864791188510081078) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 783720897994670124) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876131) (lf 1117015860944044110) (lf 1876131) (lf 1876131)) (node (lf 7584096321) (lf 9002677718788222386190) (lf 7584096321) (lf 7584096321))) (node (node (lf 12416508041) (lf 1117004865827602499) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 7896017207143898185774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 828740405016592398) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 1044949472692207636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 1044949474571255856) (lf 13355786375)) (node (lf 11216124835161333678124) (lf 7896026204447548293148) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726246480931749908) (lf 9298167918430513791028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 7305577260705321746440) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 963864884029186092) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1080963973643681822) (lf 135802505322647) (lf 135802505322647)) (node (lf 1663131) (lf 1008918473160097864) (lf 1663131) (lf 1663131)) (node (lf 8121147509) (lf 8559955859918876213260) (lf 8121147509) (lf 8121147509))) (node (node (lf 8117414155484147122316) (lf 105557948629027) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 9298276023513268551766) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 7231916388498450808846) (lf 3490065) (lf 3490065))) (node (node (lf 1044936280432230536) (lf 138551552344142) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 4899528713) (lf 8265006131814288850990) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 792718756635082774) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 936856485638996004) (lf 1138823)) (node (lf 97318390243469) (lf 1080987068958376032) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1135002771931119662) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 114361021718576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 95662008287262) (lf 8781541999571487998020) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 963856087936253980) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 963870381587415094) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 8707610875103090622472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7822230220957683957892) (lf 95662746656814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 963882476215304222) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1117024657037197384) (lf 14832738461) (lf 14832738461)) (node (lf 136905574121656) (lf 8560036924712169029644) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10773348927598900822020) (lf 1116999922857476160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 7822338316140471222316) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 1044920334828765192) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560181040999756775438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 25841409253391) (lf 85766739050524) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 8264961099116549947444) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 1071965573368102982) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 117658683621406) (lf 9076861042636729712710) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1008900880973791262) (lf 134702591025317) (lf 134702591025317)) (node (lf 991319) (lf 9298276005921082507318) (lf 991319) (lf 991319)) (node (lf 9298276040563618382004) (lf 8707745983091911983112) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675913) (lf 819754099167117364) (lf 1543675913) (lf 1543675913)) (node (lf 1007667) (lf 1008923970718318622) (lf 1007667) (lf 1007667)) (node (lf 123709958095056) (lf 9298239989218691383372) (lf 123709958095056) (lf 123709958095056)) (node (lf 16510599358) (lf 8707745985290935238668) (lf 16510599358) (lf 16510599358))) (node (node (lf 11745419399) (lf 131954482479176) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1062926485121359884) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 6789194534027151147028) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 9002839867066505691184) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 783712102304301084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 963869282075787316) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 5534662808028219293704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95667109314694) (lf 810742501865848876) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 963869282075574302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 9150539929242110165056) (lf 680011) (lf 680011)) (node (lf 136905775440087) (lf 6493893502061884063756) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 954863182198366262) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 8264925065921484406828) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 8265105231896812109908) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 7231799294908138962958) (lf 3195139) (lf 3195139))) (node (node (lf 15637815461) (lf 117653516173379) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821732469624815622) (lf 9297969756748374245422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 1044920335231418382) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375425) (lf 9076861015148939018260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 107212853280796) (lf 9076861030542101807152) (lf 11208417415)) (node (lf 12953460911) (lf 7527136358968959959068) (lf 12953460911) (lf 12953460911)) (node (lf 134705007206597) (lf 864791188845625398) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 6789077433839769534472) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 1080958476085649452) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 105558351282206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 117653516173384) (lf 8389402717) (lf 8389402717)) (node (lf 991349) (lf 6789077436038792790028) (lf 991349) (lf 991349))) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 9297978762848117375020) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 9298276037806919712880) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 8707655914397899292686) (lf 3375389) (lf 3375389))) (node (node (lf 11745468587) (lf 1080980469741125716) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 95662746697774) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 747687708499165220) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457357) (lf 9076680872263355498518) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1044949473765949476) (lf 1204363)) (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 8855401021365870575662) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1098975076504469552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946263557) (lf 105564055535646) (lf 1071971073677705284) (lf 1946263557)) (node (lf 31339638464533) (lf 9150548916650155622428) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1135007169977630774) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 7305703361494888349704) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691241495) (lf 963865983540813870) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 1135019264605519902) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338127) (lf 1117004865827618892) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 7305703363693911605260) (lf 2072701) (lf 2072701))) (node (node (lf 15369347237) (lf 112163272884296) (lf 15369347237) (lf 15369347237)) (node (lf 12953559225) (lf 9150503889449974857772) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 1107970729612066824) (lf 7986798663) (lf 7986798663)) (node (lf 3260711) (lf 1098992667818098702) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 936857585284857894) (lf 9463472261)) (node (lf 91277957880799342247591950) (lf 1008892084880654364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879339946054) (lf 7896071253637961613364) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211053) (lf 1062977065811017832) (lf 7584211053) (lf 7584211053))) (node (node (lf 7527046286980775231620) (lf 123151745310750) (lf 9003074085033454960744) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 864786790262095902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120868937) (lf 963875879145504832) (lf 8120868937) (lf 8120868937)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 188425) (lf 954862087988478004) (lf 188425) (lf 188425)) (node (lf 1548459) (lf 1080987063388209182) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 1080980466318344270) (lf 876647) (lf 876647)) (node (lf 8389599329) (lf 9002902897670079692812) (lf 8389599329) (lf 8389599329))) (node (node (lf 8486322024707295297670) (lf 138551552344136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 8855446056262632734764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044900) (lf 698139315632504846) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 936849887495389204) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 10939334723) (lf 8707746005082144538672) (lf 2617368583)) (node (lf 3288719405) (lf 9150368772665060474908) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 8855392017465150701620) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 7305550239107557474312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288440841) (lf 94568939323436) (lf 3288440841) (lf 3288440841)) (node (lf 93696104730988573316399126) (lf 1135006070465789982) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 8559928838321111941132) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164980977407000588) (lf 1008913531129298998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 810742495758942252) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 9150593983432754987092) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 8707538820807587446798) (lf 3449251) (lf 3449251))) (node (node (lf 12416589961) (lf 131952334995534) (lf 12416589961) (lf 12416589961)) (node (lf 117661100425350) (lf 7896026214343152943150) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726091) (lf 747682760227078164) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 6789194535126662774806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 85767142006812) (lf 8707746009480191049784) (lf 73735)) (node (lf 16174686381) (lf 85767142047772) (lf 16174686381) (lf 16174686381)) (node (lf 990909030104334484) (lf 9150449851752004452406) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 8707538817509052563464) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 1116999921515298860) (lf 5704491029) (lf 5704491029)) (node (lf 35737953558581) (lf 1116998268757737502) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 138546787237960) (lf 6241820701) (lf 6241820701)) (node (lf 991337) (lf 6125057699778824273932) (lf 991337) (lf 991337))) (node (node (lf 1835164) (lf 107215269249088) (lf 1835164) (lf 1835164)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 698134917183275016) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 7305739393590442262542) (lf 3490077) (lf 3490077))) (node (node (lf 15772016811) (lf 1008923970718318659) (lf 15772016811) (lf 15772016811)) (node (lf 7181295691) (lf 1116988373153153070) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091627) (lf 114360216412196) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408207) (lf 8707908120375079010326) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1107999868549251108) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1117024657037197379) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9150593962542034059310) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 891820488761327684) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 4832387102) (lf 9003074065242245660740) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 9298275991627431346204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 8855401025763917086774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641205941) (lf 9002803816279254106120) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47832446984211) (lf 1080959575597277230) (lf 47832446984211) (lf 47832446984211)) (node (lf 516157) (lf 131948912164894) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 9150539935839179931724) (lf 6375989279) (lf 6375989279)) (node (lf 139104597409980) (lf 9002803818478277361676) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 30239724199943) (lf 116553870278723) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 1080958476085739564) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 8781713106670514438158) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3342711) (lf 1071971071664439334) (lf 10000375941)) (node (lf 131403519221903) (lf 7527046286976412385308) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879339913230) (lf 954862082686779444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210993) (lf 5534653800828964536328) (lf 7584210993) (lf 7584210993))) (node (node (lf 5301854223) (lf 131954482479134) (lf 5301854223) (lf 5301854223)) (node (lf 9002857884217955877012) (lf 954858784151683102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991329) (lf 1135012667535720512) (lf 991329) (lf 991329)) (node (lf 113038991888536552793096246) (lf 1062963870396416008) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 466965) (lf 1080971125033140276) (lf 466965) (lf 466965)) (node (lf 1564827) (lf 1135039055815114782) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 1080981565829988430) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 9003056020057410568204) (lf 8389402689) (lf 8389402689))) (node (node (lf 15637733541) (lf 963882476215304259) (lf 15637733541) (lf 15637733541)) (node (lf 1026937276964839618) (lf 9298239971626505338924) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13282196226605860028488) (lf 747682759824424974) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408183) (lf 8560172037099036901396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 878296495806578716) (lf 8707755012281399296048) (lf 4765048839)) (node (lf 4362477613) (lf 7896017197248293535772) (lf 4362477613) (lf 4362477613)) (node (lf 7852433477) (lf 9150548929844295155764) (lf 7852433477) (lf 7852433477)) (node (lf 1085498367919390896) (lf 9002650693891923230728) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 149536802717704) (lf 94568939372588) (lf 149536802717704) (lf 149536802717704)) (node (lf 135802102669463) (lf 100060793061406) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 9298239982621621616704) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 6789068428839538032652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312397) (lf 1116992774085738550) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 8855247897879028072492) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 9150593984532266614870) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 6789149494732342476814) (lf 3195149) (lf 3195149))) (node (node (lf 828759099600830600) (lf 136347495546947) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528773) (lf 9297978763947629002798) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458493610) (lf 891797948303196180) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3293509) (lf 9002803823975835500566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006739467) (lf 1080949679992627228) (lf 1044949475108126776) (lf 1006739467)) (node (lf 1466419) (lf 1080949679992668188) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1008906378532159542) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 7305649318299359805448) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 116553870278686) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305045) (lf 1117009263874179144) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 936838891842076684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 918828887084433452) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 698140414741495816) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 9002839848374808018958) (lf 3440927) (lf 3440927))) (node (node (lf 59926672416805) (lf 1080981571400237142) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 114360350629926) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359063) (lf 6789194542823244169252) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 9002803831672416895012) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 1135024766928781398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 1008901980485697582) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057627309) (lf 828759096714264624) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 94568939094046) (lf 936857587298123844) (lf 11476787339)) (node (lf 16308936883) (lf 8855355975473992138780) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 8265060179407863906358) (lf 7986667543) (lf 7986667543)) (node (lf 112434676557187076642734132) (lf 6789149491433807593480) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954848892909928580) (lf 918829986596020270) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705081) (lf 138546787188766) (lf 8120705081) (lf 8120705081)) (node (lf 16980353237) (lf 1135024762163740744) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 6494001588452941152268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 1080958476085690412) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 882790748243132424) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 8707745986390446866446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 7231952430489609371686) (lf 2483101701)) (node (lf 26941189316623) (lf 1135043453861691459) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 7084369478396991160372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 114362498113606) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 5235040286) (lf 1098992671576195142) (lf 95118293049477)) (node (lf 134702322573461) (lf 94563234840606) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967255) (lf 9298167919530025418806) (lf 8120967255) (lf 8120967255)) (node (lf 134705544077493) (lf 7305793433487435923464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 1080980466318344222) (lf 516139) (lf 516139)) (node (lf 794719) (lf 9150593979034708475980) (lf 794719) (lf 794719)) (node (lf 16577847487) (lf 7305793435686459179020) (lf 16577847487) (lf 16577847487))) (node (node (lf 10847144912192639614982) (lf 123158389325896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 891797947766325260) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 8559964871516177481748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 7305739412282139934768) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 6715398554930970476572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429430988) (lf 7822338320538517733428) (lf 131956429430988) (lf 131956429430988)) (node (lf 13577312605488510992432) (lf 8559919828922833928200) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95667109314694) (lf 138546787147806) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 1135002771930857502) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 963875879145553984) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 9076861008551869251592) (lf 16712130791) (lf 16712130791))) (node (node (lf 253979) (lf 918834384642531382) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1135030259721961550) (lf 1925351) (lf 1925351)) (node (lf 1729450434685173824) (lf 6124994650483552600078) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 15637880999) (lf 1135019264605519939) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 882790748645785614) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 1062963871201722388) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134610055) (lf 864776894858919964) (lf 1062963873080770608) (lf 10134610055)) (node (lf 11879702701) (lf 8855256896282189807644) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 9150666023434607001652) (lf 134704470319301) (lf 134704470319301)) (node (lf 111830139851395719213236274) (lf 936830095480487944) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 1116992771199516702) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920077649821850) (lf 1117004865827602504) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8121147497) (lf 6051207673089068548108) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551816850382935736334) (lf 105564055601216) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 9150666047623862812768) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 7305703364793423233038) (lf 3522833) (lf 3522833))) (node (node (lf 1044936280432214152) (lf 963886874261880899) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259986953) (lf 8855301942174068244526) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 828747553654112278) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342663) (lf 936856484699471894) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8707745998485074772004) (lf 1204359)) (node (lf 130304007577741) (lf 1117015863829921888) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 8265096203806836424750) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 1044931880975925296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 98966985670686) (lf 9002902928456405270596) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1116978477548552220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1008906378532208694) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 9002758780282980319240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087519248516) (lf 954858789453594670) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184567) (lf 1008918473160097822) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1135039055815114824) (lf 16980353181) (lf 16980353181)) (node (lf 1024123) (lf 8707610877302113878028) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 1135012670153392192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 7896125292435443646508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 1062934733338279944) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 1044949472289554446) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 936856485773213734) (lf 2483200005)) (node (lf 61026049810471) (lf 918820090991067164) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330887) (lf 8855256909476329340980) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040911023) (lf 127557308735592) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095354028164) (lf 117653516083230) (lf 1062977069367787624) (lf 918820095354028164)) (node (lf 134702591025301) (lf 1116987273641295902) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510256201) (lf 918839882200711232) (lf 6510256201) (lf 6510256201)) (node (lf 9150688575524852891828) (lf 8781532959386884407304) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825393685) (lf 864790095440904244) (lf 3825393685) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 1080981565829988382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 9298276018015710412876) (lf 843877) (lf 843877)) (node (lf 15973728446) (lf 936857583540027404) (lf 15973728446) (lf 15973728446))) (node (node (lf 15503581351) (lf 136347495497795) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 8855401020266358947884) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1062934733606715404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 7305703368091958116372) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 7305793455477668479024) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1008905279020580916) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 6493893499862860808200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1006739465) (lf 864785697394393132) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 1008905279020367902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 8855401031261475225664) (lf 614427) (lf 614427)) (node (lf 136905775440055) (lf 7231763265011608305676) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 963870386754863158) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 8855220876281263800364) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 8855401042256591503444) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7305586271203111387150) (lf 3219847) (lf 3219847))) (node (node (lf 12416491657) (lf 123156241842254) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 819750794525327406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 1062934733740933134) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 918823944650850332) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 16174686383) (lf 7896071240443822080028) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 864791189248278582) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 7231799291609604079624) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 954868679756480542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 123151745400904) (lf 6510321693) (lf 6510321693)) (node (lf 8121131065) (lf 7231799293808627335180) (lf 8121131065) (lf 8121131065))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 864785691287486508) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 85221681618958) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 8781442890692871716878) (lf 3391773) (lf 3391773))) (node (node (lf 11611234443) (lf 1080980466318344259) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 963865983540854830) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 792723704772952100) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490125) (lf 8560181045397803286550) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1062963872275464228) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1135030259721961539) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 9150548926545760272430) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 1107982275759226928) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020005381) (lf 105557613084702) (lf 1098992671441977412) (lf 3020005381)) (node (lf 64325255864357) (lf 9298122869240100470812) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 8855392018564662329398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028053) (lf 936845488643506184) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838725143) (lf 1008901984982138926) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 116553870327838) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 1135019264605536332) (lf 6510338079) (lf 6510338079)) (node (lf 8389566573) (lf 936845488911941644) (lf 8389566573) (lf 8389566573))) (node (node (lf 125906229502117) (lf 10939383880) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 9298077842039919706156) (lf 12953559217) (lf 12953559217)) (node (lf 7986798631) (lf 698136016963354636) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 1107999867072856078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3211639) (lf 8707755006783841157158) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 1116978477548159004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423038629232654) (lf 8855301945472603127860) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856946225) (lf 1071986464089030764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828892453707908) (lf 123158389325854) (lf 9076861061328427384936) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 95662343831582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 696393) (lf 1008911876090298432) (lf 696393) (lf 696393)) (node (lf 66528440148023) (lf 8707754990291166740488) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 466967) (lf 963869282075697204) (lf 466967) (lf 466967)) (node (lf 1548443) (lf 1117015860944044062) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 1117009263874179150) (lf 942183) (lf 942183)) (node (lf 8389599297) (lf 1044949472155336716) (lf 8389599297) (lf 8389599297))) (node (node (lf 11879637157) (lf 112161125417036) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 9150593961442522431532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040712) (lf 675618011243266062) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473717) (lf 9002839851673342902292) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764852231) (lf 89620666892316) (lf 9076680886557006659632) (lf 4764852231)) (node (lf 62125695688749) (lf 9297942725255005323292) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 9150539922645040398388) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 936826796945555464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225005487863463944) (lf 107213927022636) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802102669491) (lf 864791188308672542) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 9150593972437638709312) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 8707502790911056789516) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020038606868) (lf 1080963977066709046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 9150666041026793046100) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 8781325797102559870990) (lf 3482023) (lf 3482023))) (node (node (lf 15637881009) (lf 131948912164931) (lf 15637881009) (lf 15637881009)) (node (lf 126457193447558) (lf 8264961095818015064110) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 792718756500865044) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598025) (lf 954852741669879836) (lf 936857586492817464) (lf 598025)) (node (lf 132504104607917) (lf 954848888547246108) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 918834384642572342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 9002686722688942260232) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704687637) (lf 1135001675037114412) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 1135012667535654942) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 963886874261880904) (lf 8389369933) (lf 8389369933)) (node (lf 8121032761) (lf 6789140486433576091660) (lf 8121032761) (lf 8121032761))) (node (node (lf 1835200) (lf 954868685058244672) (lf 1835200) (lf 1835200)) (node (lf 4362592287) (lf 8855301941074556616748) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 639585915689353224) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 936849887092736014) (lf 3522845) (lf 3522845))) (node (node (lf 8633859947400709554314) (lf 1008923977362178134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1135002771931070510) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1062939682415673380) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457359) (lf 9076861016248450646038) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9076861023945032040484) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 1117024662070427760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 9298167915131978907694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 114362363895876) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 42334217805837) (lf 13086818334) (lf 9076861041537218084932) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 783720896249823262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 9150548930943806783542) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641074869) (lf 9076590792574226530312) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 1080971124630487086) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 136347495546910) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 8855401037858544992332) (lf 15101321431) (lf 15101321431)) (node (lf 139104597278908) (lf 9076590794773249785868) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 56628540203047) (lf 116561319460936) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 1116987273641574444) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 747682759690207244) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9076861011850404134926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 1098992669428711462) (lf 11074117765)) (node (lf 96218744414351) (lf 774704903049543708) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1008905279020531764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194665) (lf 6124949611188743929864) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 136350381572126) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424645268) (lf 963865983540641822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 991305) (lf 7896125303430559924288) (lf 991305) (lf 991305)) (node (lf 13798705064517816729654) (lf 1071971069651173384) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 466953) (lf 1116991671687995444) (lf 466953) (lf 466953)) (node (lf 1466539) (lf 1135043453861691422) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1117010363385823310) (lf 1925349) (lf 1925349)) (node (lf 8121098337) (lf 9003074034455920082956) (lf 8121098337) (lf 8121098337))) (node (node (lf 12416589991) (lf 1008918473160097859) (lf 12416589991) (lf 12416589991)) (node (lf 954875284410613892) (lf 9298276000423524368428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803303) (lf 792711602964226062) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 936857584076898324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 8781541988576371720240) (lf 9597689991)) (node (lf 62126769446957) (lf 8855247889082935050268) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704818709) (lf 9298122882434240004148) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367650955440) (lf 5534689829625983565832) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 149536802701320) (lf 107213927071788) (lf 149536802701320) (lf 149536802701320)) (node (lf 135801968418983) (lf 954863182198259742) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9298276011418640646208) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 1116992771199623222) (lf 12684861581) (lf 12684861581)) (node (lf 12953559213) (lf 9150395803058917769260) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 9298167937122211463254) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 936839991487938574) (lf 3375377) (lf 3375377))) (node (node (lf 1044936280432230564) (lf 136352529055822) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 864786790799114286) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 9076590800270807924758) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 1116982328255512604) (lf 1062963873617641528) (lf 5033271307)) (node (lf 3691421747) (lf 1116978477548503068) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1080963973643829302) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 936838891573641224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 864786790463569966) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 117653516124190) (lf 8120639543) (lf 8120639543)) (node (lf 15101305037) (lf 1135023662652096584) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 8560027917512914272268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351843) (lf 1008911880586788928) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 94563235069996) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 738675560167014408) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 9076626824669780443150) (lf 3473695) (lf 3473695))) (node (node (lf 59926672416781) (lf 1117010366271782998) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 9150503890549486485550) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 1062940781927301158) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408215) (lf 7231916400593078714404) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p30153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f2918c13d1f5248be01b8078a34701748d1522d874a0f0a8f0d1e1035148ae29f86308f5b1eb43c85221866a091290fc03500f10aa61549014a43b0e9490e42a9827e402c90f91f685470aa41518344a3471654910817d234548a61578108a44f0574057522582ba05ca911c54b0a9a007a8a6c39f079a11fc8a643d9873e0b2c1ec91ff244347843f2521f81a603547ad91a71df94876020841d0781486e24684e6a433057401e80aea42f0d8c38e52158d821562909c0510b290b8e336834485bf0b7c1718344902b210c40a853aa42311c415786aea41f057408351a38b2e468a906c5d30c29482e1ce8029076948262e98630a40f19242cd8630a40b11fc1608126a4070e2439746bf8eca1dea35dc1f5068914de35f85370d7548060be85970596069a8ffc17d0b32069a8fec47f024947ee1d28573078547e616e8124a3ef075c80151f1827647c28fac227034947ce11080cca3e3446c7d451ef8fca47840d24595873e165424183cca3db1f94407881f0dea16ca8e8d1d10f3147ae09d8fa8a3d3046c1e651e7a21a1f8a8f2c2af0215478e36e85a322d547864078796a3bb1f948ee85b2883f137420f51df8aba16e28eec80f103d476e8c48818a3b308a40d24569873a15a422e83b4893f18b42ac449d893a136c24f511f80e2447a8ebc45109354756334857d0ab1474e22f83b4a19b0e9486651d18f9620842da4489873205ca1ecc59509120f32177c5a900ca0f62176c2ed06720bba8bdc17b22f5473e0038003024147360018122a397163402c81a6a39319a437f86dc87a70e9c1e951c780d60f5a15fc6c90d96049215dc2bf06660aea8e2c5730b99470e1a7834906962d828e0c4d302530e1c39641258252003c09246b38d9611b2356c0e30209186e35985410d59185e30d853f0c2d46fe198872ea37b212c3cfc82f0f3d46ee2c585b8a37307ac11b51b78b020662234c46909cd46d633486aaa36719a42be86aaa3630e1417451af8fd621243fa51ad817e187c7c9418b82f600ac100818a8c3319842e98618a35706040dac5ab036945a61c091688f7f20fc3df51a9829e052c057445388a619ca419c8431065469e04080c4a34b060c0f7801ea3470b1c0d351a1802215628cfc59907970e7c1e5519d873e01741e6519b8f1620d64158834a333011408351978302169c2ac4839866e139a3d7c8390f5d46562db81a52327032c40c47ad90821eb28c8c1ed0489463e1d2803b0785463617f830718d9462e0bd9109031d0ece1ce83b2a31321043f0518789b21394210518582f6062a8c1c06100f146061228630a2ff18c40f68344a2fb19ac273517b852a158c017818ca2f315841f485b8a2ef1a9438f40b781c6041a059c0b3000a02da8bac5230db61cb28b9c14706f604540b55171828e0df4060816ca2df0e0c360872c8d1f1a843478558a2db0e0c290872d0b460d8c28087210ba6043a8b5c52122cd45a60f682690495459e1c1872ea2cb1d543be51638a161c82087c71f0e4219a42bb855882130424003810ea2c301141df474f802a003c062474d80021d3c3a6515f8bb20fea1edc06f07b54576360872d09b619ca3b5c83f0ed50f6e1d384950b520f6a8adc3890e6145662b983bca2af18ec2c385baa2ab158c0c5446d870e1caa233c46708da139a8a9c5870c7216ea8a8c36102e9453e35e85330b71453609180150189452e0bb850302e545261458344a28f0e9c2cf83d8a28b0114238810aa287210440c50bba1762a2404e8a44a283038c093513f874a05fc023801ea27b11442734829908220a26e8cdd109cd44ee3c3881aa273160402383c08fbb203c3ee478790861e1a89bc6690db944d62cf91308f1f03941a247538ea61e3a046c14f011944ce04480c487ab0e9c1ea5131874e0f5a897c5a5225b16b4123511f874e447a895c733176d44a628b851d1735449e1c0839aa24b10dc891c7570efd448606280150241447e2d683d6a23b06040da511b81c6048288cc0ff01f6007a88bc15102e944562a786aaa227141423a5111874e0f6a887c3a70b5a0f6a413c1810b5a06d23f9c8510fe51ee641c88268eb71d6c3dc510d90861f6a3fec8510ff91fde21e87578eae1fda3cec8490f391d563aa8800a21709b41cd51098fba203c3c6510786be43ca882c7b5107e1dc2881c7db1086206a880c14f018943fe2e98612a1fb07b412350fb8b3a173287cc1ed0c1a065410b484d8ae21aac2a485cc8eeb1dd4426482d8eae20b2127c2f1067e093a87bc183030a0d1287ac4c30ece10ec3ad87f8a1e707b410d50f18f2221043ec50ef84c609745c3476f8f9e1d96424876e8eb31d643b250ed86ca07b4133819121d6106c10b50eb83220d9410a50e9869e0d2c5c547b390921eca873c3a90756139a872c35909f64302871c2a121b143861d385a521bf01bc1eb50dd8bca081a86dc34f069a2a0286cc1ed06ca0d1286bc14509f6055a86ac1910439434e1ba8373179d434611b832b059d433e13f82cea19b15f41e148138f0a032e42087908193032400680ca8f571d6c3d5474b8e96204c29d47a7905e1e9a3d1c8510f45432e2288476908f212442350c980be0312863c7cd0ef321443bc478190221e02862c33305d5430e1b282168eeb1d643ba50c1828a02640ac90bf81b642f63b788490ec142ee04c809b1729) (ReplayFast.packedGroup 6 0x21443dd4805905620ea3aec8430eb9000642080008ccf20c433345d19046174229dc8170a75134640684d08f93202c26847c7900a13423e2c80709a10cbe3e4832e8f871f1419747698f8e0cba3a4c7c3065d03863b480e080031d2400047518ea200027d4c05723c13d6e02e91fe85df0e9c1774efd87ca484a73fc3a7238d209e0bf91b68317159c0c5482180ba467a3edc521237d1f2e1d4915e8f3314748b845ad874a458222cc3a522b107de0c181f687f70ea41fd4165829605920ccc17f03310efe1d283be878b0e941e2428f830a0a3a1ebc3ab08b10f061d283c0877b0e941de43b5870e45d2158c071104d0aa61d29138825f105c1e040e381c64044158805d1ff6015c7ad8e7f025e018489081ab0191087e228849681c7087c2d68ffb074e39fc097806107ae15342d290190f96402c154858d074e39fc09780610f323d6c908900d07d245e4881881b1f52210c01b80e30fb60ed400f47cb9cfe04bc03092308f3339fc09782a90b1a05f40308055046206943cc87cb104245e4921449587d2440a10fc12f05521bec37486f12016407480d84950b520b748e441a78b1a05f48a281a6825f39fc7e98efd00c6400c097900a8433086419a821ea00739fc0e28efd9fa639fc1548ffb02fa163402c82b100ca477c0ea90031dfa472c3cc87cb104220f48d191f09dfb39fc02c82b100ca0b2c902901c876b39fc01b82a90ac20e7400a80811dfa00b41da856908b6479480d51d387d2474a902c5a9226147c689882a90b52169480e90190dd218ec35e85330b69468e1d391a31cfd47a60328078a3bf3f4c09b900aa34711fc24382ef203916b62d68e7f202f01948984df58062474a3c8c15d020a0054056455f80ca0f662d291308563495415842e58ba61842158ce7f0f220ac47d4813d03aa402a158ce7f07b23f4c03082a920220f8c928858b1bea00dc07191df0abe158480d900d08e20e9408582af0562402c8d19205203a210440c82e521ee405a172c2e50241477e1ec8fd301c639fc03082a920220f8c92891438b1648148a191ba8f230aa480883e30b16400c3c8925105520f647e9901107c605f42c5839f23bd1e464208819246d0f66154901107c6494409881370f220f647d4900b0abe158480e901b23e240323f0c57924391e460be858b073e46ec40c88410f221f848f481a6a4a33fec9288fa91cfe018c9178e7ea47b038c91e52519cfe3fec0e2813d2015493e3e58798a02f0aa41f1858b202e168c930520582fa0e7c3c887e1034e48141e6523d85ce049a91ac0372305484673f91fd807647e602f8078818f0014063519582fa08a431d9194a327464c2db51eb8c8a16da8efc7910fc2069c1e682c123f945362d185d30ab1440e01891792206474a8a2d1930b7139fe73f82a907de0f0e73f91eb1ff6013c15491eb1ff60f0c8a2847f24aa498c7d491df1fa61254037901d229a493a8f8c6ff242147ae92b9234a3a70e742b091d2878748d48a2847f1cfe0aa4808839f0b1601441e687e30fca210c40787db103e494409d901b1f5247ac8dd91790ab640341d28045078547ae09d8fa905521b7c374901d242240342b0802909720ed28a2d1f1200639fc154923524aa48f48fc901d0b1247ac071926500de06fc8a08ffb058205f402781a70f321f2c4109144a4cb47ac15491f9203a162491e9255246a39fc80880510b2a120c3f289a31a0a203c188881f228245e42dc9251000640342ad83c3203547ae8f58e7ea3f348f48fc9234a4c704ec73f476f8ede0e3a8efc1351cfd47661cf91d888df16ac16d91c888d311bc2345017855216e48ef855f202e406c8ea85d324c3454c80c514f8b12453a92fc39d0769497631c85b6a4b705f40d3525986d20d1292bd1f1037e400a8f7c17d23c208c48f752538b4648220dac06d03020b9c0da524f8b1a05f40d387990f96453e410883d229d47c691a8e7f249e11fc9299011055209442d881e100e204d47e982d923e1495637a82a8a4a70aa41f7839f0b1601441e687e5101e04fc09a813b103e402c7e98fa901c6494480d82af01aa3bf401e815d020949462af86f1237545168bc85b9201a157c80d82af2289493e1548e7f04a216c491a81e123d604d47e9806d05b245028ecc485079920260be91d890031344400883f101149362c691f4a49315842c3863b0b6d48de32285baa42319a42be9210a1bf082c1a250158e2e35b2154d0150552167c1d390df246e39fa90dc4912435437e80a82a90b3e0e9c09a90df1fa517862f08680a46f01941eb43c388e20f0a154d015055239fc91b81db201548de1548e7f246e4922925c38b02e50aa680883e5055120964218824a493404415483dd201a0f9491c8e7ea48f1494922c38b02ed490e8069239807601e23e0c8510f820cba8fbc59f23890aa615490152472076c8fb524187fa489a91fc717172d47de80a82a91cfe48e491e91f700ce034c7ad51f582fa47d291ece7f026a3f4a91dc0ab020d48e691a900b246f018409b8fd2a46b402c09f8e7ea46715bc2e986490c2947862c88433079511f62a786308553405489a82a91cfe40540ed9011201604bc7e981c903b23fec801847d00f14536160911a88fb166402e817d000a001c01a8efd01a23d6c0618121229a088416091e10fc904be03c8037025e3ea223cc47909aa)) (q (ReplayFast.packedGroup 6 0x34c836909f073247f284fcf9f00a63b1c0678f41244a427a23ec54908f9427e02992651d8d16068f38820837f16040df50858c9e4712821c345203f19b41474fcd8c8a14ba7d4c56323e1207e04287ca8fb307dc1a243b18bb607da11dc0e707ad04762b185870c7607048f840258fb23fdc0298ec7004a012c027904300a63b1c09d813f1f9a421416c911a804b04740298ec7004a3d041d890b72172033c06a8f9f20da08ec40c86f522a508ee3ec8ff721720ec485b85870196208c06482c10476496c82141bf808e48b208ec3b1216e014c1f78ec6804b0ec485b80531d8e0fbc01290ad00a63b1c0df906d01a604723ecc053026a3b1a0dfc0531d8e04ec09f8fcd210a0574244411d9f3e01ac8d34025a1720ec485b8587004a010401e909f1f9a40741d8811d216d00960298ec700a242e41d890b70b0e00947cf882b1f52410c3f187e50f0e207c3ec80d320da06dc80f8563031a16e418281bf21091f663ec90b2a3df158493047d980a63b1c0138029203e427c2c0812e804b02040298ec70fb200a4012909f1f9a489c20b90b28fb302040298ec70fb2427c859841724cd45e6886881b24b91f6604083b1216e158485c858700a63b1c3ec87d7076649047e647d980a21f64886918910360f3425691788df7019c06243b180a63b1c8ff906d216603547a09263213e00a49269231215a47bc1d8803f007a407c7e6856d107e00fc80f800301021f643ef91df0ea61bec82143b180a63b1c8ff906d216603547a09263213e00a49269231215a47bc85c859100a202043c89043045206943c98797221a1f941e6926907fa128c1d8526980a63b1c933d22724cb04ec7e64791810201a406246fb8ada014c7638029031a461414881f90f223f348ed86faa4c715cc097501b808a406a097c041025d498692f83b324af13c42279255880e1fb43e448098b262022926d24d1f3d494601e80aca43b0a5c90e524d80a63b1c8ff80d320d9490e0379134a47b15b41d95237a4260692918c59f1cfd48762b5818ca4270884064521187ee17728ffc0531d8e075c8fec13f210947be0298ec723de0f84020909e818f031c03c51f1805607ec8c251db80620a540c646f789a6126a211c53d226107063c3881b0b6d014e0e0906d0dee42b4029901f0846008401d8037006a427c7e68f4107ba117c0fd8df4908301742cc8808907f117c92f405380a600e48c146fb838e421237bc05300c207048368423004200ec01c8037006a427c80f8fcd1e82117c0fd86f7226a42da37bc3e91be9108e8c1805380a642b40328423243e3d02029cff70dee3e7c02984231e82121441f9043039242dc0e281bb0b160f8c842901f079a1bec2b191da907f12140298035038241b41138599107e42dc4208485079a47be1ee90b3213e15cc097483f8b320f8c41f83cca3b7476c8dd51e98486030a37bc42308523d02211cff70dee108c7cf51e1807201e2211c05f084537d62b691852212497a37bc1c101a241b2211c079006e04c47e641cb8676086a0e0c42303aa42140e08df51f9a07640e590b7203e16348bd85630ded07060e08f9f00aa37d47e681d9216e0f8c2c690ad00ca07540e59085203e45ec3c280cb034a08c41ec90b89beb00dc6fa91831fed37d60ea8137210907060ec90b723fa427c1f491fd213e072c80f81d9216e10a47a0802b0ac6075484281c123f237d401b90b30c663f348bd878d0fba0ecc1fe84448def1e1c40d86f70b7137d6821858d210a37d440d878722f647847e651e5802a042a8f0c03723f110a602f921e88470704821411d8c7242e203dc42309ae10a2000c59900ba05f41cf80cb2312477c7ad83cd00f6047400051df8b32017406591f30349476612191d58b4e447202dc05b23b1472e3448558a38f1ddc0ac51bf8416175c8b651b785060ad28d1c28b08a5467e0fa8558a32b121c35e517588e20f128b8c5db22db020c0fb515f897a457a8b0c69f08e5457e2548d60835304540d451598a4a05d28aac5010e3545161b58164a2730abc23951218f8e1db2881c4fd08e943e687c8aff022a31ea87cc11b022e2b6286ec03b218b15cc1e050c1807647a280ec45f200516f626d852c8b77479c1e6452f8b7a14bc2dd501b88e2433280cc06507a940460329146a01b1484296408d87f20232127c385049d0bc619f82f0a017496c3a88796a00737d42b080311036443492f4ffb8b160f2a7e9c055249937d62b085b690a316948884849a18a0e6a421c56f0b992106113883f8fce493c0d2449f8b46127a41dc35721811e4601e8790906316348ca482f8b1a48da415c59123dd208e0339120902f0d6486e412f874a04ba408c06d2479203e1d291d4901b05ec8aa480ba2da45aa0abc14502ad059e0a3816682db051c0b647198e1e1c620c4c17b0311063e0bd818e831b05ec0c64159828a05620adc14502b5054e0a2815282ab05140aa43b1873a0ec21dbc39d076d05be0a3816e82d7051c0b54169828e05a20d4c17d035106860be81a0879b0e7c1e641a582fa06920d1c17d0345201e13390f8879f0e7c1e747d787d237d23c1c7d70f051dde3eb87768ecf1f5c3b347ef90221fba3a8c80f0ea11f9640787e48fdb20bc3f64763905e1d8a3dac83f0f691f1642487c48e9321243a440e1909203823f5c8490fd51f1e42887c68f77) (ReplayFast.packedGroup 6 0x35e246fc02109ca13646ba803b007200dc2138da5111236749768dab25de237c6cc8da509b2138c23a845f17194bbe6cc8da509b2138c32791351b4e11d432183dd08be33ea976c5650c8220343c3881b07b2369c1ef858b0b6d4bae06a8da8a3d3035488080d31b2d37ee6e491e91bf538060a580f31479367e39a8b9488c7118c5c6492b829e47a2484c909008e00ec6bf49099b0e00e46f848dd85b2473a46dc04f10110ffe1ff88d989be0cf4397488991124bac6d7488983f607fc6fb487390e608ac1138e0090e7139426f84d909c636f41148dd090bb053c06643ff866e0d0c10d84e5029a13640a783ff1c22368442e8def040221cc21383a5003e06042a688871bf244c40c58e0b0f0a166402e80cb034a088406688dd01823702439cdef040205340a788d9080238241d2801f0a8a0f0242ecda11c220cdc1a1821b09ca05340a584d9029e05fc89f801f084e382420088db013221ca1ffc3ff066e0d0c10d885d029a053c44481fd03fe36740bf801f03fe053c0a681fd1b3a44fc26c84e5084e367c1a1833d220209146cb892b044e17a4484492b9b3e0d0c19b833d09b209146cb82270e4224aa444c3370686086c42e83ff25de136427284272202222246cc14d029e236446d801e91bf36a42008e1e91130d0c0a6833d029e09149768889003e237444392f111b1222646f88db11124bc60608dc70802365a977c3370686086c0a7814d074a007c2a283ff10ba139419e84d90782109497992ef1b3e440496e92f11b2d4bce0a7814d227e37b4880814f029a0e9400f913f067a4b746dd92f1844e4bb2977c14f029a0e9400f854507820ff444388dd0aa6153419e856703161e243c387b910364bbc88092dd0c624bb43198441018217cc2f788e71b9a14d439a85b4a5df154c2a68343067a193c6b9c63110bf440412243ff866e0d0c10d885d09ca053426f833d09b2053c6d78dff07fe007c0bf85450a9a37dc0fd8d731c4644c471588dd0782235421283c910be238c3c987871f5238d432785cd0d921cb26b9c3370686086c0bf8df71b5e07ec0a5885b09ca13641d684271197026c46c485f829e166402e885e87ff0cdc1a1821b10ba37fc6d7861d029e0e941d38e231c5600b42cc805d07fe37dc0fd856d230a232c3c243ff87fe38d40e992f09197032c42fd1f525dd0ffe6ff83a71c5601742cc83a51c4600b46b983430286052c19e83df0ac24bcc3ee87e524be0ecc1e583cd09e20ffc22785190f8a1fd421d80b9044e091442f809f11954bce02e8599029e1e5c7e992ef834a47cc6e7485d89ca053426c814f0302007c1d2842710ba36bc9778df703764bc606a8d8ea5df052c0fd92f090bb136427283a5084e0e9c97781fd0ace236c42e8da51b4e00cc9798dab0c82162c1ef92f583822032979c4d909ca0e9421381fd11b621749798da890bb052c0fe885ca5e7193c32188eea5df0e9c1d2814b25de07fc978c8db10bb026c42e52ef829a052c6d28da71b3a15940dc81bb037a368c6ba8dab00520fb4320858b0b6e206c886925f08b604e40838d98a5db05340a788cb1192007a975c1fd1b394ba608b8168a2ef141c1b49176a5cf027c0ac52e589d6027c0ac925925b14b8e2bc857708e54b861b7850f259a1c8434492d6a5bf176427352dd8306060412252db85664b2a96cc4eb253d4b5e2ff85f50ab14b5634886a30ab14b4e27792d186ae02640ac407b889201ea906c64b24194b3e2848697259b0dbc38f481f903e139a950c50f25414b0e1a5825325854b2e2bf8198a593172c38552c787124b16364824d8a461cb2124c24d06760922961c1eb040d4b061b485df0e414afe0d582eca57b18ac90142fda57a310c17e8c28a57b0c0c17a8c80a5771ad439652b98a42480a95bc7ed0efd05be13f816ea56b140439052b386c61c82958c37f06894abe29191668407023c101525d846e497421d51c58cde4712956c775046d4aae365872c8f7b1d243de82cc8eeb1e043d4415ba5461dd40ad52a98f4608da953c57f0af61c8a952c1eb04ae081a951c5e909ee1c62950c36f0e414a7e1f98406a53b1a6438f529b8aee483229dc7510a754a6636a86d9252f18042fb8558a52b174c2bb8610a50f14041b68521070e1c84396872f0bf64a1a944c36d25114a4e0c882b4a5231374212475b853e1d6c3fd528f86da4a36280871e82df0dec28d811f0d6e05bc167928b8f7e1df2944c50124f94a1e2d1810ea50b1474060816ea507064415b528188a2126293fc3f3087549f63028720a4f701bc88d5279a24610ea93bc5a907a549d60798156a4e70cfc10b52718676085a937c4c7080d49b61548f2ca4d70e04125526982360b3a933c27f0f81499692c8404a4c349640ad525d8f561fe292cc7ed0ee549361fd84e6a4830854913c1f10c2119ae30d857f03321aac021866b08e947fe0d58244a3fb1d5c21b51f180de0f528ecc09d01760954836c16d1fef036c7cfc7630efd3b1e2b691f080a700f4086814b02c6139a012c0531d8e009409a8ff69e8301a48f44025804a3d0483640259f3e47640124f419f3e019c0298ec701aa469c7a051e78b320692357c6af0d520a0c92c51d9847a03247cf51c581ca0a3a8a9c3b1068942e603491d8a16f08f406450b3846e1e9c3b450ad8a421cb284fc06b07b13e7e7cf80531d8e))) (q (q (ReplayFast.packedGroup 6 0x1261cf807d017a02ec1e78a4f0fc6044c04a874c805b017c03391e8805700b48f0885d07fe0ff4024802d1b5228f401580d110e6125416e80330ada3ea4763487390ba00ac0688049005a36a451e91011b8e0fa41ee8dcd226a372242ec3ff009200b46d48a3d005636946ce885d1b4a00cc2b683fd07661f7c3a9918504c201e46d2814b09c600dc6cc911302ea117c2208cfa90bb0fa41ee8dab226a369a1ffcda900920cdc1a1802d1f9a00e410a83ff241a00ac0a6814b067a05cc1cd81db038a0c34123812110ba21cc8968049005a36a451e900b09be138c88a85a909364062896c14b179e29245a28ab7022a02646cd43ff809236a426f833d07fe192c39751159b5201240168a3d2262402a1ffc0490aee0cdc1a1802d1f9a00e410a84d907fd402e88a83e92015445670e83e31c41402e1ee8e289f9b01e40164a3d8af200ec51e4fa9a2120eca70bc5d3240d26361a1833d131936a66d4802b01a244046e542b3866e13642e682b303b936ee8808dd09b671a243394db187d6387a016cdb1005a362a6d8c02b005a4baa6b9c6890e3d2636123885c9257445430948d586260422016c02d11b121566c28337067a0e6c31e838d17cd162640981a485671c0c38f402d805601242e9864b005a16241598d7501a224ac6bc47d787ca0fac70e46e9804e008c6ce402d805a00ac6d580d51b191ab602192da8b73192c90445898b360d0c19e8d72834f1be41c6898c805b01241a1814d066e053c01685890b72190489f8215034d19061ec864107da0f9c2b446419b120f7c6c345b980564bac6c54589805a0fbc016802b1aea03446bc858907c636222c4c343067a053c066912d1cfd15a61ec8e1c834f15e40d34495a20236ea16ed1011b8d0ace880802b01a603546cb411d89be0cf4396402d805605340a7802d056635d46c3913f1afe3ea408e87871b22206c37a814f029a44fc6bf856323760f646c442b380561bd415980d51b490ace015814d0296053c89f80d51b3a158c01382b310361e1c0c68291026a04ec6cd8d9905b3011435642b3829e053489f8d9d0ac6455c8dd8db107b2369a0d3c415241900b601586f50059068e02883cc805b00b40d182b3221a069a159c0290ac2053c3eb925f0ad2116c1598da3019e03146e142b381aa052c6cc92291b6500b60d18d751b0a00b42c385890b1a36446ca8d8105b642e4976402d805a15840a6814b0b72125440d8d7b221a1e1c92f85691d8e116c6c98d7f055e010c08641a38ac205340a581a30b72125440d910d0f0e04fc6ba8d7b005a3b1c92f85691afe116c6c98043056604320d1c1a3034f206c7e641a38b1a162c0a6814f221a1e1c3eb813f1aea36246c08d7b1d8e06046bf8043074e007a049c5d3232d00ae015833702960cf41cd8172805719047078049029a00ac091812105820b6416e8df91c2e024c9798e150dd2069c911804f1036360c88691868127138c26f8497074e385c374858d08fe05340a792f7003e05fc6f78563034e453c02a924f1b8247cc0d1402b829a053c6f292ef01260e94015801f030237e2049d23f029a052c26c84e3020e44e4082402b9bca1904707858d00924bbc97b8da10686053419b814f074a44fc00f82151bde00ac02c817d0296215443588d51136024c089811520154bde1f48e091c023832979c3ef07d2360c01d8e08a5df37948f48037247f04c46eb51e9a3d23792911c5890dd216e28f4c1351b05461e01d80371c121f5c6eb4e158ac2158c70480471bdd38062bc8a3d882a0f02320cda1029e05343208a3d003e0e9470483a71c160d0c19b83dd1c0208540a5886d0132235a700c1d103a6381409f8d82947b19044848049030237e40bf8def066e0d0c10a85530ade05340a5833d09b20d0451e86550c26173438f87030dfa1a5c34c8e0505d6385c08682c71bae0a544964a3d82fe0cdc1a182150aa615bc26c8a3d0c2a184c2e69187245a2d5e34b871e947b137c19e86490e5d24260a6814f244519064848e09004201242b78343066e236432485d30c82360c01c8037042a37bc6eb86150ada117c1fe83b70fbe1d4c0ed91db1c0919066d0813b1bae053426f84e3019e370409f8135246238146f2812322360b7424b43ff8e3e185a024c3ff0c82012470489098076360c0228908809319046d08e1107fe01241008def0072010c6c189098276375a0c7c3ed07c228f4707404989b213941d684270c823684708840107fe0cdc1a1821b009200e40218d831bae063c231c1391c09063e0c78dd7055a38045ab418f9bae0eb426c84e31c2a11ec231404989b213941d684270c82368470884010aca0ffc01083370686086c6f7818f009247a448482af0e4648fc70a51e99b0637bc200856503161e340f387dd07660f8451ed1351c15242620085650296042422d83b70fbe1d4c0c5418f9bde052c51e8021006e375c079814b031e1e343ee8909076d377651d809b16f919063208daf01a244046e748df819e373a320c3ff066e0d0c10d88d923d24bbc27184d9007600dc23a84e5084e237c0ff864108022e3497b92f307b2377297bc14b121303d451e46418076242470f83d91c3a190471092f18c9e1112320c5670c82162c1f192f0a5e7139426c83ad07ba109c5be52f18382062a977c3ff11b247a419b83430436237c88092ed81a2) (ReplayFast.packedGroup 6 0x44fc3a980e31c6638346fe85630fbd23768808e0901a6371a3a9c579025d16060338ce3000646a2215c04d005a019c215800300d608342c0442b8ea60134215885f90be2374880849491bb019c244c343067a122242fc06706860cf4706848990be1222215c7530ac200b4039842b1c1a203401f81e0901b0834033442ba202034c6de842b0fbf013c4184753809a0e9c0168889007e1d4c03880730686052c19e910104960ac40f3830d02e51d4e03883d88b03383424ac0d31b9510be6eb80d31b6910ae27284df09b2138c6dd43b39be2376c2b18e250b0e16dc40d878722f604b470c88dd1bd1050e8d4802c809b00b42158143009a00840148d7500cd013603980670296053c02680af041a02b421781f904261f7c1d983c2885f0ff424a43cb842602b2026c067000600f421783cb07fa013488684958b02338a217c03f007a000c0fc804d0f0e20340698494809b01340a687e301a610bc2c583cd08fe44040918db5025a36e2217d1011b9101360a78051009e01346fd43cb829602ca0a1ce0b00a2019c0a5814f17de019c0a1842e87671d4c40641438b1635c404781430296010401f8e151c1237bc46f80b303f220343c2878d23121f741e583cd07660fcc28c91ee91bf019c20d8e0c885700b403388df1c16384c028842f004210aa217c20d1c1910ae2c58d71011e019c0a1814b008200fc7048def1c1a106c05981f9101a1e143c691890fba0f2c1e6842f085647ba46fc06709ca137c26c84e301a6363c6b78dd11c66237c1064d6f8b16019c0a5863b1ade338c8d480b30042010401f81f91be2158c97a4d6f8b1601440478143005249242b0881b103244348c483b307960f341fe842f085646a48f78003234e35ba6c7c067029638b4713841b041a366c0598021007e38740fc8df3249244ec4064d75a352338e20d841d1c3d2fbe0108029004e38246f7841d042602d246fc00322011f9e2bd81e08b130cdc26c811d821e04722c0c561076512262e985a50c9618c21f6c4150551083620d91a8835305340a785510aa6007a089c5a30c61019e033820d035237ac030806f022506a6033820d0352019471583e3026e38d40ed8e1a835304d46c741139c560f946c740678352363c10681131b9e019c1f641138352363c0898e231c62366c6d241a9841a012c26f84e30351044e106811300c6363c2448e1100d235d2089c489041a044c7088d8f026a37ac0338d74822737fc2448e11022608341a184df067a138c02f806500c2373c1228e2b1bd61264113848517dd1226089820d0096137c27184891b1e06a602f806300ca01846e78dff1c5637ac24c8599090a016c57f87e70176493c0d44489891204fc70d4489829612221f6c1351bd5044e10685811b1e0fb41f08e351c5601bc6f5858903ae044a2c4c20d00d6369c6e74581841a01941ee8e2a841b160471a85891c460fa41068daf2202373c46f80cf1b1d237e46f85891c461364272820d084e36bc1a183370296138c01b803908ea377c10e845f14ee338c04f8b8091bf44046e7820d1b5e033c03c8d8e8b1316246c788df00f136960678dae91bf00ec6c7858991be08362c08e351c62366c711820d1c560f6471b8589004200d401e8d8f1bbe0fb48e985871c62366c711856122f116262c08e351c62083471583d91c6e161c1d38d9b1c4615840a6814b029e24240568889003e39fc0fc8dff02fe373c6fb8055046200cc2c44d7d90264612106c5811c6a38c46cd8e230ac2052c0a78d7d1b4a37941fe8da9015a07e41068df71d8f00cc91e87df0ea646126f2c14b029e02bc6d4c035007a363c09d8dde9b3701046cd4da59c620f9c1ef8d8f1c4600d46cdc417235135f67088d7d243e363a67dc343066e052c0a780af016600fc10b45819c62160489a8cfb1c56363c6d292631c460f8401491011b9e10cc71b864f088a0ff46cd8da781a638426cdce3124c6388c0e681d71bee386c91e91091b35369667d8d8f11bf36bc88088de9b3715b40a5814f230a476c0fc92511bbd16061a18337029644d47158cfb1b1e366c0e181cd1bfe37dc2c08daf043a0f9453a809916fd16060138e310cb2498c2228e2307fa0f842c0923c9b3733ec6c78e111afb44046bac0d31b9d33ee1a183370296053c0e981d90056085c01a80ac911305340a7818100e2007a2c4c589230921ce44482011bdd21762ae85b6819b01a406645b99c1a38cc4048dfc87ff1e7c3e942dd829605ca099c14b02e9044e0998e1a812b169c2dc40498d92125a016c02d0092025406880d31ae90256024802b012a35d46cb8067026a366a04ac049005a00ac025833702960cf406a8d8b1af201ac03480671b1236046be859902e60e6c24280950fce493c91b40959b0216641a1833d079a0f8c1ee80c91b1a361c12385730c9e166c18c85cc809300b4015806100ca017c04a80491b4e03446e440959b3603446dc4049829605cc19e8337090a0e6c015814b02e6018c0018095009204c46ea40498056000c0a5817309be0254016805f00c2138c0328499067a0d0c0318245009204c46da4095829a052c1898104809305340a580d1044e2afc09881151b322f541848104805b00ac02583430296137c19e84e31b4200b46e080cf1b06018403180651bca37e41228e0b093205f42cc8485009201f655f80bf1631)) (q (ReplayFast.packedGroup 6 0x1dfc3b1877d004601d408a87bf0eae147405d852d0882036c06c8caf07e610ec21582290d6a04fc0de407580460e0c2b48cb707120324658808f00ea008c1c18aeb07122f7c65887990ef61ecc2b48cb7070e31b419d833104a209545b790eb2512086c10a8c33197a10bc0c3827f06aa32ec17c867b053901d61c18aeb07122f7c05d838718da01d408a8f511e92110413a8caf013a2dba03ac38315d60e245ef87990efa1efc3bf87a70a4202ec1c38c6d06e2044403a82390466187419587290d6a0b5203ac38315d60e245ef87990efe1d8c05d80dd0eae1e9c28e852106e201d411b861d0e5214b4047838907062f7c57580bb070e0cec2208caf013a2dbc13a82bf21d604fc18d8f6280eb07ac1178b6f087609d41f98f69088232ba011c3830ad232dc1c480c919622bac5ef87990efa1efc3bf87570f4e1d8c3bd851d0a4202ec1c38c6d06e20cf41698cb90c3e036c06e843b087a08e411b807507e2133403f83f3033e0cac0f584e70b121c9c1e3802315d6051c4b289690b7211fc228849d079a32cc08887e30eba1d3405080f101c116e66368aeb196a047c09284831eb1162629087290d6a04d409f82ce8b0f13e404d858181b61d7c3b087790fd649bc0b645698706138a272c60f22c5138e2928176892b32f45358caf06b6122604d815888c70e24315872a885f259c4b586010bee0ecc5758cb10c0e32bc1f980bd085614840bb442b8a3a1cb439483710c3a0f2e93c816c87671b1c90a42d385a6096412d8cb885a72fcc1318bde85a30cac1b982b3071d0b0e1b9825303d60e3c19782b3858608ca106c03f04260662014c58b0052158410691bb097212b42dd925e841b00a440d8819221a462492f84a3034506f6169832505a106a61c480c8834f14748928168829f1c44389874a8287039480f411d808a45d204ac0032261014e8c981a4809b227c05e899a806b16743984021809a00d46c58143009a00d401680670686052c19e841b07660254122824b00a6363408e8d89074e22243a98021007a00fc6c386411af635fc059845f03f237d208ec04d006a014c6c680671b0600b41f1858b041a0104231405380ce050c1a1833d012a092c32585d325ba09141d9804d006a00b420d8d8309ca053419b84df09c6053c2b781bd24c644d491986111afe361c6c481f900660f746fa845b08ba117c6c98d7b038e00f40298d850736007c34c81a6812b050c0268035005a019c0d480950caa1684159811d04190ace0e38d791b0636441158854812b06a40268035028635e46c1802d00ce363404a8d91045618ec2c382b31b120e9c4448753007a361c6bd83e920390ace1f1843317d902560d4809500cd06a61d9804d006a050c6bc8d8300ce36041138055035236248f387970fca0acc6c683e3105616546c88d950c96494a159c04d006a019c1d981431af2360402a81a91b1200b432a92631b0e0f744158d910b3648220d4cd81005a106c6c187530912361c6c882b303523632159c56107d220c20d4c3a7029a053c2b7859f0caa10ac0d4801f0c2205fc15943b3805a019c001820c828700b40338589000608340268d8b006b00b401a80670296053c10680ad07961f840fc81431212012c032806301c60ecc805859b085d0ece0a7814b015a07e48d483fd0766387a0a1c067006a1f840a18078876715b47634143806a46a4033814f029602b42fe81f902860834025806300be0ecc2174035800600d401544639b0e1584033841b02960834059803f03f235fc1e18787103647aa217c0670296053c056821301c6387c1e18785019616e21e1c0330ada46120a1c14b029e02b409cc607015d0136016804d00ce1f846d8806702720832026c139009a2034016404d809a050c71343b386860cf48c04143805a0ecc8d3849502850ece0a1806b0929013602683c300460ecc37481d1027e368a1d9c06702720f0c0138029085e0ecc6f8442f80ce04e41e5c14b029e0f2a1e1c13900ce00b410683c3005a050c2178791092910be1a1833d048e032424a43c3805a050c033804d0ade174c324842f0c22184c20d82130786019c20d859b0c92174c318822108c6090c24a446380ce106c1fe80511bfa338c8f390f124790f0e03983c2885f019c01681390296053c057860f0159063e00991a0828738340338143083600b20a1c1430273000c0158041085e38240c78003005600f42178dd7009a04e40e38462827310bc09c8e0b009a01cc033842b1c1904e6001802b007a10bc6eb8067009a15bc02881391c0a071c2b48df91c2626344158dc0885f01342c087df038e217c09c8003005600f4217485f81a6370a3efc0030b13469c01545818b02000c0158067009a15bc2b48003131a034c6de4581800600ac033804d0ade16043ef85698ba619242cd85690ba6002400585888fbf066c001898d09291606001802b0caa106c222411d8012002c2b7833709b2174c324811d0ad3184405486128857167c001802b007e15bc0a684df09c619548a385cd03ba1c0418881210935013602683ef08550136026842b805a383c215800301a6469c6e6442b80ce083471743b3883a46a2026c04d005a10ac2c083b310be16041d383c7111201042b443b3805a013421583a70fbe2224020803d007e3824712863b07651f7e016842b0b02019c0a6814f11ba) (ReplayFast.packedGroup 6 0x4a0e60d9275108a1de45608da3173549d633a871909e61ccc607869f18392e6e14e8167182604541da8bd697230e0c88a8bb9169a2ed455680bb172248ec5cd4b9186fa02ec33a8367029644540f48321068a0a0c1538b67131a1dec3bf88470ec64a0c93a8b90a50713dc2f18718a4eb14340b2808f01b549ce0ba836724650cbe3c0832ea4df1df43b58140a4a7130438c525183be079c031911ca49318749564b7584b209545ba4581817616028abc81f040d191e0cd82ea8a770df40a3838306ba1c3c1ac81eb246e459c3cd861d1b8208dc0c387a522ae0ada0cfc2fb071d06760cf819d0a7516c62d886469c1b0de43e047f7a58a2ed45568bad170a02ec706851b17361dfc30f83c90fed48fe34c8d44a47b176c1a251bd86b21f7c8de885ea477187c6e3523786fa1de43d1816d046e1444880523384f248aa159c77b0efe1d243d382b2909f1ddc427522b87060e6a89fc099227d48a6313872a806b166c01a5223817e036a871c38705061a8c96a86d521c548560f68267042d483685e80dea3eb13d48fa51ff86f60b4a8fac0f502ad47ce02f8063048947be938839aa1bf0d94287875325420abc15290df02c947ae1578164a3d30e04134839aa3cf002c00e8106a3b70d94351860b0e39476604d8154a3a70d6c2445115a22a46ee1c18176a1af0d6c86b51a188aa1b0c3468a0ca33f148c9015197817a03728c9c5df1b21445688a9187862605da8c0c6b5049945ee7ee87171fb5213e4278718a2f33a7438b8e98827304e410a511582ee44541b2839aa29f04548a751758d6e3d628abc27d0e91453e17f8f4a91131424444514d966e1ccc59a514787ae139a89fc075217a035a89dc733183944e63dd876ca25b397438b8e5aa22b09cc0bb510f85061b2c17551018c3a1cba093c061024d065e0cb807e879f187c1e750f183ce077c03191aaa1c706cc1754dc987123722868c0a70429431e08a82cea03b187411b4fcd81563f326aac4bf096e35526bfc5091afd388e05e851d05a536066c08e228d0b466c34250199b1635122f9c3691c3517c63b781528a6317cc29885f0a0170c841c74fcd832209d410c4dc98c5e18b46e44fa98d321d4a694c5e71a513b1e13a81911c6f181c10c4df3958237cc59a4e359b1602f47fb458189e21602719c3ff258538c630292a09c5f02f41174e2d8bb6044a715c6bf0911389e873810e9c4b026c85f4e239ad61d046b44e1f8ef2362a70dc60322c538661a684889c2b2fc405d8b009c270ddc6c544e189aa13842134e1186720ad2707c1f106890b260a387790f460b243e04817966a205c556420386ce1c3c3ce874910be09f41018d249b8317940f582048f4302ac6e04203856a14340c3820302c91d6606d87590f41382670483c9099a122a706cce30f3234ea704c3c9086d37e66fc838e9c0b172c13a819103bd335e1be816c99ab33543998cd699c702ec1be8ce2903f1e7c3b9416182c202ac40f4dff8d520ae26e1c1eb1b861b3a6fec7a30ed937ee28e91729bf3431c0b34d6f89ee17a46b74df78ba6085a6fac50521cd37ce30f8b1a9be314f49154deb807a48ea6f2c08f00e9377e0f58dc71a85376e19f8335056d375e64d811715c537465cd80bd1559283614386729413282450685589b9f17945c84dcb850a007a6e4c36521b243dc14385589b8f1e641be92ac9b874aa43b642c984660b240b34dc18a1a059236ac6d90da936f63ac87d49b7743dc8cf83449b63323c05e8ae29b5f096412e8b4c9b53047c0b34da7983a02ec59b4da58a8214f436e42a186ca0a826d1cda3180e02f45604da3817602fc58d4d9ba18e0e3a6cac0410789364e20d84469b2307b41b2802121c60852409c8130311363e04381f69b1702f428e816c8543085c15083449b031cdc39d8d669aff04040b24d7b8236356a6bac62f0ab11b5636a85589ae302fc06e4d6f813a4a7a42fc5e910bd338e28d816c97df0dac055821a931b02ec4b2c11502cd2426316921091bf1f341c748dd823e146c0b5488986ca04040558164814309d405046cf89f64b42362c6c50d9e156242fc09d040d1fbe3f787a090bb08dc3d187cc8ecf1d9c3fc48558322079a335c37d23b1011e023866a8e63142c398402987be00a241fc58d10b920ee1ab92e49073146c974483186a649d2415c36525051c4e0198df4806300c441f471180aa47d2333c7110ccd174638985d08e4f099c393482786ae1ba2078c36901e101d61ad8074901b00cc91e47e380ba479a3efc359254508362bd820c82870a9c0a1411d8afa04723aec36325691d4e28792cc80e301c48874047808e209a3a6c38322ce45343964731882a102c41c87208e4f0e2431781af21f91ba627c92e68c8313e43b792e68c770aa43f082148c2706c402f81e08c1f03fc0b245bb89e603d41ad81568b7306ac8d841298a4204a22c4c4ff088214b22b4c34b04ba0e3a24ac4f525a1122627c8488885f04d47ec42d586f60bfc08a81670efe1df43d387bf21a10b4e0b68f9f01b90a7628d811702d508be130883a837b0e148ff40f18d321c72070c33f0666064410b407f86ca01fa050c365062e064403fd273250501d627d815880470e0c1c48bdf15d615a465b8cb10f321dec3b2802309d2140c27f85010929008e1c1838718da2bac1c48bdf0ad232dc2908cb10f32)))) (q (q (q (ReplayFast.packedGroup 6 0x5aa987c6d102454c361b192cd86fe4b32985c27f109d4c261b18b56a60f0d2414f4d2986d602ac3d0821501de061c14d4b9b973634a45dc5305841e09ea981c6c308aa125a929ccf9243d479611182cca18f1df43df8dc09b9f181c5f74dc184fe0bdc8634a1980ee31f22dcc3110b71211e139857702960e040f690f714320d1433681430ab205940d7820d21fa09142cd84288f4b003c8d3479d85ee0a7a323c00523c90a4e2f281eb06b21c3c0a390b3046e1e943d4879d108e1e046e0816d0526494a119c77b0efe1d243d3827d0c8e08ca5cdcb9b0bc6373a5cdcb9b17694c063368d548153064c0544e2b9c56362a6b9c36d1ae54bfe17a8d9a8f57005c00887aa9433286497392fd86da0d1297dc3f702251096282844908494be610a85d30af61842427c353109e055a97bc0170022030a97ac5fb0c161b52979c6c923ad406659b8ca506f64062933c2f7059d44161bc92669beb441441849eb9bea27aa054c0a904294bbe1c1928aa5db19c422b828e8853085421481e0a5d7099c0d5838521f94ba603c81dc851b0a341a252e78aaa007414752e5802a001c05752dd86be4a8a272c36d09c94b6e0bf818103bd4b36187839a96af141c5ab484f81f2213a961c27306be49a211ac19b04694ad60678140a30f1de48c352ad8f9a0bd48954e098122382456752ab802e002405652758a1649d2893c1df224e0792954c4f9253d4a8e1c0826d25170c641cd528386c61c7a93ac60924e71a5438d51cb8a16458c38f85f90c12472a934c37f247f0c341cd41b383660bb291dc61f087546c634b871a8dd34a9440f86e88f871ed43e151878f9a15a289dd13b037921261bf86cb109145361bd87bb0ef20b340b3819b0172091289ec0bd107144ee19f85b8a2570dcc2b440878482021a893c0392595445603b8d70925748bc77042398aee24aa11ac239064e08d234dc57504311a2e34d868b1aa9443e27d8830a2171a6c386415786a613d407c81568eab1d5459a48dd86f62372871c53d0d55412e05e8c4e9c131da46274de3801e04126ebc11f0a360b3c945816a9b5f09c48934d818ae21aaa427d105053d1a1e27d835b109e01d2341c017001202ba01ec03f007a0ad2299c6870a661a0a6bacf231d46033c7bb4d558c5a35d26a1c6f51e4934ce001810699f3003400180b099ab0e0488543bb8032002c05641038776040c8894c0f9aaa33e425c8d08974b473c8c14091812205da5cdc5e91a491d461b9838e81231d4413680908ea305dc18987509723147405e91fe96eb375c458c11b022a2cb2422cf9f02cd20b605e8d44902f153c2a386dc8fef1dac3be47518ea205da3c8d04b1ffa0804788424b84961e4412347ab818a4b7211fc23f23611da605e8ff71bf51d566fd8d428ea3024438cc35d224d1abe1b4929c8cef360466a8cd88763141489e4087810e0ec22e8ce971ed2033c78b45b189723532048d1870121161660e84ad182514ee35b926889e7115c27344cf8d3e14245c843ffa56e4a7a101c3872555067615a857f057105261ff8206812f36bc5ba8be4812305dc0ba809122ee1d4c34c8097164a12e459b409782ea0d9c0a580910ea60e0c87b8da3222a45dc950839b24e6133c06482510d32025c0a481eb04060672267c6910d3215dc35785d703ee0064871420381760df40db8115131a0bfc3bf8f4b0f4e049411b85230c3a459a0dbcca32476323a0cec6991ace48ec91f4149974a12e45db411983d648ea04bc69922ee303c25c8c1c812305d41b3927307060e6c12887f70b6207ac0488b391a6635a2048c5b10fee4454939817506ce0e0c1cd8251108a368c1018df301220a0c15b81b70e31024659a85e5116222d41ac870f03d60d9c0a5829115c60de411b87a50f4e1eac3ce84f3102e3704102808f0122025c0c3856b04fa35fc15d818d0ed22c943c2878d099e052433b85d10ea206743a5804b0232161488d911d1bc5080e0ba9273108a1fdc2d8836707060e6c1288da306b21c3c0f5814706fa14ec3bd874904fa080a29dc37d250605b4288853a84071fdc2d881eb06b205d41b383830736094493988451b4648dc3cd814b040a179410145b18fee05d41b383830736094442292730296307c5608c1b06b217946d185b105060ed41028c130f361de441c45b19b461fdc60f9273183617940ba8367158221141c1839b04a22f5c1bd8b9b0efe1df43ab87551c1244ec560837b17361dfc41685b10e1938265608bd7022a0e0c30e91670e56144429186b51826301c7048bf0840b0adc1a2818703d208123fbd11524e60e0c5dc9115176a44ac88a87f71699354e28692de972304048654845a4e605d41b38383073609445c88845183e2ce46b481eb1a6702ec91d8d46908b05d41b3927307060e6c1288b910cea44541ac927503d6211459a8df30bca368c27987a5046e08d41bc819b15c61c66887914c89e70d9c3ce8847102e1c6404784f31afe2c92422c1eb06b20d9c1c1839b04a219d405d92370f36211410185e524764a9438c808f09e635fc699420386ce0e0c1cd825103d602ec1be814706b24a0c3bd877f04061e9c08082371aa618748b384a30a46356a941c37d131a338c65183b51ab549d61ac817506ce0e0c1cd82511582306c2f2927510961e7c941832706f6081c5eb808f076a35fc60984a3181d) (ReplayFast.packedGroup 6 0x10a65eb8c1308521adc60e42e182ea0a4c3a992a10aee143c03d825107060d841cd831305e6052c87b82390d6a19a41708e0904c2096c392852308de10a423d824888532f1c5608bd72636304a149c07b04a20e0c0ba836107360c4c17985a704721614396872b0a22148c30e829305da098431c8733194e10a435b8d5e8c73318c4168ca5176e09fc0f68c63166e35146b58ca520322edc1aa914d0efe1ec43ab8d2924fe349a176cd6705da328c35b8d5a852708e403d825102ea0d841c1839b0b0a1cb4291831305e6169c6d1863904b60a4c60e46399ace37cc651458580f609441c1817506c20e6c18985a704721ad471682e10e6610a223dc6b507061d3c98e8345048207b48b38b6716b62ab4291827f1bae2eb2214cb39194e31946a3842586f6431c6c542e1966a1d546518e1518c10a4e12d8733183d08e61c3817500f609440bb81b786c248fa0d8c0c907121eac170872a80f705dc14981b102ea052c1b08383073649a487b831300f61cac3968523024a08e40db8753254215dc5ba8f4901920b86120834525ce4c0211cc125105a36c44588fdf0d6e34ec05e8b2c836f0a4c0ba836124d20e0c1cd807b0e5a148c092872b06260bcc0d8814b08f6032485c8241068a09f411c82e1036e318c59b8d6b194a0d5408a914d1fb21ec4694844685c319b46c08da7085108e61c1817502960d8403d872d03620a4c934839b0a4611ec064872b04820d1485c812509ba0c4c1798d69047210940dbc1251aa61b847ee88b1036e0b82212cd67176e2cdc6a28d6b194a2e442f2811500e63f6c87f856f0fcd08e630d8239203e1e94212447b824a3d2445882e1194a06de3998ca680f70a4c0ba836107060e6c1899269036201ec0db831307060d840a580b91b4645a439381ed0e4a0d14122866f263a06e436e845702c208520dbc38302ea0d840a581b703da0d1498e8015001e039406287a1088e3da20dbc0c90c71021e2878e2680f70a4c0ba836107060e6c189814b21ee49a40d8807b0a1e1d4c95086690aee38243928523226e11bc2ce81b71b46021a0dbc249048e07cc062800300be4b2c0f04087824a03240db88b11e9101ee0d88c0f03620a4c0ba836124d20e0c1cd83130b0a35a40438ddf1b6209fc426845b070605d41b086b51c5a14341cd82f3029643dc72885230da611448b389eb093e0ee423d815d089201ec835856f0dd64192728c2ed0e662ce46eb8d5e909b0a4c0d8817506c249a41c1839b062635a442691b304721144889815d00f5021e0d8829302ea0d84934838307360c4c35a8e2d1ad20bcc6a981750a1a0d840a583830a4611448b384e70c72021c8998345001e4c726a9c2ed0e66354c6534e2d98c62cdc65290191c2b0dec86345858192368c31c429382ee05d414992a103620e0c139826d0732161439585d3240e03246d18c1b1c2916160ba814b0a1e4a843a9857706de0e0c87b86691c12032439285849c2b359c5db8b371a8a046460e4e09a1ce1d326f9cb3518c205bc6ad429383620a4c13686769bbf412c567482d905a2cda6d3c57f0d55354e6328d5f02de2ce2426c6690d5614f48e4429382ee0e640488273019206c41498585a2ce148c2c242938c3a0a4c6a9884d1b4635ee37c86ed1ef9354e60d84bf1c29306e37c86f51ef10a4e6d382928b0b368c2248f770df216146b391ad1a892e6e1868313051d063e97b818f0ab10a4e6b38c63176e2cdc60e8d6b06fa0a4a50cc5c30e1518e62248f68836306c40ba81770b4f0d8497741b182ee05d41b0827304da0e0c18c81b101924b1409285a7001e18e430e8da3183606dc4588f4b14321c947ac82c723aa3d1a50ccda302ea052c39686c7022648242ed92a11eaa0d145cd80ed1aa518e62d3817502960d84139826d07060c6404881b101924b14092872b0e5e1ad436384d305da368c31c834501ca059404781b71162382417b8f4a836f2b8c5b38bd703d606da2d3c17502960d841368383063202440d880c9258a04946f9872b1b46169c38581d90892377c7a88e571af60b1450c45a78386169c3838631203e48f26f9c17502960d841368383012206c496286b50d8e4c741a282ed1c5a18e60f4827304da0e0c18c81b101924b140928da30c7237cc7bd8f611eae0b140db8ae29be7368c1c192c5024a0c646f98d7b036e11246ef82c51ea106de0db8bd69af711247bb46398386447400681f70bae18e47cd863f1f3918e631c86351f310bb66308ca3166a356c13f82f71bad06c60ba836107060c64136827302961b2c359828903620bb40e1870a85130054144915283630e0c9628123036201840378d7a9bbf11247af4d7b86320b04365826d0192368c6bd826d1b460324224813f1cad35ee7bf8f5d1ca23dd47ad87970fca3bf260dcbb51836377c59a4d699af6185c69284471ad22ed42f490668327064c86853258a1211d26bdc6171736111c83342e19af6328a074c2e101d13b8e722813b1dc54c8e0028003018944de2698523226e1c7a2c3c37d0176161a0c7c18f0032030a990c60b0d2a1c7298fc09906ee38d23aac755194503a6074931d8cde0a3a98dc27f1baf0dec6eb51afa53e46bc93f53198a0e11ca98bc36b0f41453608a914c8fef05043fb81668c1f14241b580a70c1d4c5604d920d09114c4e05d82d2a623448c93f526fa4de)) (q (ReplayFast.packedGroup 6 0x16c76441e78b1615743198057029e05f677a803923da460c02d8ee8829f089c02940638abe1104059804700a2193c3258633018e06ec0be81e70b16018c7658f0100ae157437a85b31032053c8c48ef900b600ec8c18ee6829f206c40c910d23120f3423f805b0b2a00c47738f0510223b62031c58b073e02cc0bd85630b6e206c40c910d0f0e46240a7826503fa36b476b80571ff60f34216843100c600cc92f92571019018e03192391e5909965be8a3b16fe06248c283c307e613e41a9802f24c210120f3c1bb1e663b4477d86f503fa14bc5bf881d017e07143d78f21071a09920bec1bb07c60fa47998efb1e4e1bd40fe803b07820efc2be81c509fa3cd438d870d0e2e2efa028c64b0ca618cc7208f1b0aba157c78a80511e0e018c0be83df24723c4a0bec6530abe3c54319864b1e3615740288f07018e3b3402b817d0b1618cc37a85b3103246242ca8f1f0c5606d2063c0630486031a0bec58b02f90146028855f1e2a16340f386f50b6620648c4805b1dd6460c0038df283cf01840beceeb0dea477402d40518abe0f8c78a4047888202cc327864b0ca618cc02880471e323c1c78d83ef0c3a05f478a83d900de068e09a8eea82fb1634027883f1032032c92d918910361574029817d073e20847ee851906f220942ae80bf11a607ac11b925d0f4e13341f983f50bd6205438b82810d72199a023c0510882193c325865303460f9402380b300e600a41f3825903ce07841548f0887cf00a41f38b7d14762dfc5b783f309f210143ae87f117161ddc8e943e784aa079c7878f0903fa0aa477a41e78fc6032c40c86f5105d011e220864b0c9e02cc0d183e500a201cc3298f3b1e1a14ac0f3804704aa07f43f18eff0f261e5c154910d0fca3cac7ee85650946482a023cf3b16de07940f0875d06260c645c580470e2e3cf20f3c25904ba18ac5a241a3888202cc32781a303ce16941ec83d3001a000c28f87cb07de36ac1f58f2b077e0f0423482db8afa3d720f3c3ef1e61068e02884410166193c3258633034506e63f88777104d068e06981a31e66427c76b41a381a6068c84f83d900de04d476441a381a63c2c7988ed1009e1574909805280a31104059864f0c96194c88f90c700a23c5479986f507de068c09f8f208347034c76890b9062206e48688b8880a31104329864b0c9e02cc31990c70b160f9c0f38f1b0aba16dc40c91891d9e068c23f80510b2a016c09d8f1f1dd63b6c16d806d22813b3e09f8f1083cf1104329864b0c9e02cc31990c707ce162c028839f0c3a034c80181e70aba16dc40c91891ff6068c46981fd22123b2c01482a91d9d442612180c883cf01cc014926d03cd400e06983e720063b5c85c86f5061a0c445c4825d1975400e06983e70b1601441cf861d0aba16dc40c91891ff6068c46981b921a1234e28c85b71032234c5be8a3b029e0fcc27c927f028a1fd43b287eb0f8a38b4202844f2005434612e81fd04aa3b2c85c8243061a2f7a863d11f1e763cc41f290c7037204fc79250c79e3201cc0f38eff03fa034c76a90b904860c345a2825916dd420e2c685b51032032c38887e31c72427c721504b8dfa46d2029c58d00a508b61bb834904fe0e3c11687cc8233030408c501986d2140494e4fdf87061cb27bfc56d1efd20261b290d91c1e18c2248c49124ed1eb602e822910121eb413246d18da20482400c80109153f762cc919c8a6700cc22e82970a6648727ecc0e321063ed614c8fb49f3b1b2c3648c7a9a371c5c7414ba7974e17a468d4f9b86ba35fc1cd4f998a0a11ca7bfd18b076d34ce0078d329ef713ec1174f7986be47ba7bac033243a44241db4621888a14b2299d19b0a65107e27f841f0a59163e2c786209ec3140c0b24f5d89fa432a35fd0d70d7e05aa7adc3631c353d5e1c4872a9dfb167c1e94e918bf24842728c0c124f138b627c91d89c0b0c5c702402980a200a2704c36d264136a61bd8da8921307d44844dff868600842ef833704351ea601380e285871ea41614df380ba450a320c3570c810a360a6828c832f15c40cb4ddf897a12a45d84dd186ae05626e5c371068936c61bb829c99af02ec66b4da38ba2034c0688e44908f003400180ac883b10744234d9586d21c8a6bfc33906620ada6b4c015000e02c26a8c17f1aa1359e28787229ab70d9c6bf4d53869a05626a8c183042d34a62ef802099fb07f40fd8f38975b0da496a8722850b0a141439146966b05fc0c081e2909f05fc4274aa1813628a2464c25d04b2232251cc8dd12f513ae27684ef09d62a2a517c4bd095212ec68249eb99862de44138a70909f06040ee484d8af20ef2423c5791b291c9604e8099145d1c1e3838724905b12f425984bb19f91f9e04d8a388f4b09545f147a18ef245ca3aac367029643dc6e583448e4b2a8412a8ab48e0f097412c8a9e8dd30ae4334819d1bfd1b86254866d897a12cc6a8442f885e3a5a31cce9102763eb2116c37d028e08b22c2c507236111ee04f85e70dd110a63a9929b25410bb62bb861485c3141c347871e852719f4427422d8ef21eec3e08167045a0b3211cc56f0aee1c1a0d8d1c50689021e0a5808680f705dc11c807b04a205d40a5836107060e6c2d382f306260a4c38a850f0ea64a842bb82e10e5a1cac0d885230ba604945ba82ed04c2096c21488471ba22d9c5d69175176d) (ReplayFast.packedGroup 6 0x230a2a5c54b0a861732302c73f13bd0a963a9836f02960a941c88344842717ac950850f06de052c2a88543003a155430a82730c0a05948df82131032206c966828f068a0e4440ec0130a96447400592e89037152c2a1881b07360dfc2e69250903700742aa839117360d1240cd2a106de143c0b28213029620441c890de902338441cd460582ba17ac95085510a86185413980130032030c005844b00f202dc48289ad04b617422f5d2a10c0a0dbc7ad87e50bd636bc1dd8511016e235c4ca889f0cd624122f5c75306de143c2f58165003a002c157810b16ae02dc25e89b0901b180c95047e5816e269a3ebc36d24f91f0e213865708411ebe12981eb0f2f03046e3479381863d123c3c60525651bae3e1829a8d730d8c915466787064b122f5c00b00323d6c71880b08b6f0e941d593248b170dbc0b241bb86ba06ea227c50b0d5d0fd613f82f90d6e375a1ddc14b0a1e439a070c0e1105506ee14183090571031e141830906fe0ba2026d27f0fe61db2014c0c7009a00a41d483ab037619642948441089e139a0ddd00d018f02dc29584ff132a140c43684fd0026002c00c80af00f2479c04d8ee2809b162c0dd8501005202dc2a58543003a002c22285cd07ea4064272899f1266235c02680c710da04341dd80f9013236622c5c5b50375113e009800b235200aa173c75d02e506ee05b802903760b9c02685210aa2150c00580190a5a13fc30880af136a265443685e301363ce2173c5210aa2152c173833d0e5e18c419b854b0a8617344da92a30e7625aa0ddc0b7135901360a58503018d012613491068053113c026852d016e01244b5817110da002c0098079074e0e9400c84fd09fe267c8f38995015e03d404d8ee11dbe3b940148e3a809b013405b889f0016004c03c83a7003a0e9428f81bb1346048c08b8e4d1ea63d3c0148f4c889f0b9c02680b7009225ac0b88337067a02dc43680130032162c1cd826d04e6030c46b83bb0132365a026c0b70099012602482e70296492a024c0b7133616dc4d680b70a421624296899509d2140428184fd07e626d486d886d133e1c3c39b8145136201244d18519089e1f1c3b684888b6f02dc39d89b50b6b140480645b38a3e12622c5c0b7003a002c18c8313136204142c584b9133d166682e900104023c522cac3812321162e1d283ab2205159628f852c8ac707f41e141bb8026006406240b7837601dc05b4561803a002c1d283ab0ac2042a266c3e507de0fac84444818a46139a22fc3dd07c63aaa1fac697099902de24080b707ea12ec25f8a13009227dc1d383a50ac6193c4e983c908bd158e4fb83a7003a004c1d286b3116e2554095811f1ce20f74737456188e61424082455d86ba48aa297c0331efd13361d283ab2631121639c89e48093148c0244481816e11241fac3a5016e0fd41ee83e51b0e0b9a22fcea708630fa475a43f5816e0e9c1fa8d8905cd0fd605b83a5074e1f5c173c3a907560b9a1e6c27925150b9e29582818a52139a05bc0b7074e0e9475483dd1d6502de1f580b684cb0a0c1b2929283cf0d7c13992ee838305f48e941bb8026002c03c418989021f1a024c3a7075601220bec09b24c9053e07790d6818f148487340b7874e0e941f2908680c714842c4405b8a7a151c30a4057883a04740b2405380764332028c5670501011e290844880731404941403199020bec65d40018882194c325864f0166011c0188f3b1e32391c2af8f3100023b5401c8eff03fa01445bf80bd154501460598f3b1e323bfc0fe856700a23c941c6805307ba3cac1e083bf0afa13f479e871b0e2e0a5c5bd8f9b16c10146028805380760f74795405180a2071478640519e32166438887930f0e06248c283c3052200bc7958ee51bc648e201ccf1908820aa479583dd03763c3401c8ed50b321c443cb87e523063f742428ef28003193c01884410166011c723855f1e62194c78c864b1e76017c06392391e56159400081fd23c23bfa000c3dd01663c3402f80511dfe00cc13287130f0a116c22f800123be3b947798005016d014602f91e08063011c22080b30c9618cc028803100a6015c71c909f00b5015e724855d00ae016e1f18e4280af447c71f82270dea420a029c047088202cc32580311c921574028863300a6390c84f911f1c72053c71f4053808e1104059864b006239242ae80510c66162c0298e39029e015c71f86f50b6620648c483cd00b6165423f8e3d1c960b9c0924053808e1104059864b006239242ae86332426014c8848e3e80a701740294031888202cc02380510c9618cc2af806303ce017c91c83f500623ccc7878f2d0b1615842db81c1103100c62ae80b307ea017c91c817d0b1a16dc40d8819221a070479380311255070602f91df000a01e20becf0b0382162c0be43f580be48e4218428183fa46120f3c0630abe1104059804700a2192c31981e7050210c401d83c10afa0fd42ad8f3f1e663c3c375858b23a23f4a218c3e307d23c9a1fac55d0abe0f8c785858d1fa6032c40c86f50b690f9e00683fa85030f8c76841e7888202cc31981e70ac607042c6814f0b6e3b5c40d81fd0f0e09920e0c5631e1e3c2c0fe858b038209920f3c4410c66079c7878ed71e02053c15485611e59079e319855d03ce3c2c768814f80aa053a0f3c55d0c66162c0f38ecb007216dc40c91892306))) (q (q (ReplayFast.packedGroup 6 0x52c083810510c224b40798dd9026e374a174c33d0302004400d818505d1041e004801b030a05fc15b82b50d3e041a651c14b06de43da64bc88f017623e25d6c8f116fb233433d88f696f72334079885a85d7148495e42e985d24c3c1754ae592820c044c74a1f90fe02644784a13940e263c39a8988940f1cf43a18a2493fb09fc93349f78d8e1b0446b85848bbb0bd498d44d78bea135c39784d309ba1c8419a85dc89af0cc419d872109ae1772236c6d508d9279636b89a693b30bd498545d18ba2368c72b80d51da521ce01085df10e526c622f8ea69347003400180ae933f047c17c86b706f6433a026c04d0911266e28c83c90879265611d817283eb07d4748423b992226542678ca3133608ec6394995933631cc0478ae506ee265471a8c90932b133c651899b18e61cf4655825904ba2f645b48389133d174e12c9222899f266c639895715ca0ddc2678cab06de08441c48bd904b202ec2e989950ebd174e06e807718fd133e4d1899b18e6133c6178301069e2b941bb89b11952174c962877907121f345ec8259071d26c64cd873718e5133e4cd8c73099e1cdc65444cf9362325c26789a3934632724d8c99b18e614841b3834f15ca174c3bf87790ec61e9c3e689b1094632724d8c3770d924b14394833b071218745ec8259017608dc1c780db03d60bcc0478b69136243522e9c3770ba5266e4cd81711945266e4ec899b097a32a24efc9750e59266e1c192c52612266a4ecccab02e2328c39a8ca907064b142548c9c93a718748b541278dae1b4c2ac4007824e001c8c149b58a2e335a4d8c6c9134e385c38549959c3e32422e9cd8b192108ee4d88b6912ae1cf46558ae506de1d0c6548b57192e1d4c34492a10aee143c0a581650476322449586c7094232744d3861d0c5e1ebc5ec423b992e0ff44ca86150ba6175439484e70d9208ea4d8c9570e7a32ac572836f0e8632a45ab8c9725421d4c2bb85fb133e13941d9838919122f641f980c1132a10aa4d6c5211fbd0b6623b82d908e5269e291872885db143c9508753130e0bb24cac9950a42328a4cac5231329268e2558c7e933f0db44ab821119461d0c6548b57258a266e64b899589423272108c5210a021cb44ba872e809f39443cc4027804e013c6be925a84130824108834489b31c7c26984d90e5a43dc1d9498786da35cc70487210bf615624bac5a30e42174c08741298d9604a2035c06b07a925be2e985a50ab125ae06b90bd02b1256e5ab858506660cc48ae872b0c4e235a4aac5cb0cbd087e28f821e883b010420e83c50afa1c8a49ec5d5010a0fea005c00b17591d56005875485c3002c170493380164bd2495c00b239524960058d548d17002c345491f80163722482c00b1b751b5600586d49203002c94c43b380160eca049c00b012523d600592968d8b002c362474d80161d32477c00b25c1235e00592d691a7002c96a48d180164462461c00b250d127e005849e917b002c8d2468f80161a3a405c00b1015043e005810e8ab3002c2ac401f8016007a408c35d102122de898854707f5227e89a80032189226629186c90e5121b601d83be90d301e401b816490ab2d2405e8a9e907f1144239441182ca11d423b80410afa10441e0415b86b6027c0ad482f867e0cd415a4825800e473240ec5210e51206e1c3872e903309e493447e587061caa3e1c2790cbd17ae10081fb20cd00a60fd87128017002c01487e48b6f147498887988b2b4c446c5456181763b4a1d2cd9b1b61002e1d2800a8aab02ec12a8f488a8709cc42a447b86ae11ea242c0bd24fd02de2f3883a801700a43f2800b016d0a961348594816f00a43f280b7135a1cfc4d8401d84c6037200cc311257d004e1ae82a480170e9429284490032004c06292470a860e9400e800b130e27641c180bd258a048c2aa89fc8017150c00c8013018a14940058561017a12122b0c5430a4a0074009873902ee0e0c9628123140e155608b8f50801705d41b781772546002a2a1c0b7113d0e9692383a487570db439043a98fe6187421d43a78ef223721d2c3a704f209bc13a89751202234444c80bf0a2a09441d483a50f3219ac3bd877f12de1d943b192d301b621a4047850d0f850e9e271852522a24bbc91592690626150c2aa85250bd61aac00e801302ea04841d385610b6d0e9e1d383ab0dc2181629184988bd717ac0ba455d86ba152a2a8c3610a9709e497742a5862a0e6a119c3090ab9084e3cc83f31ca1002e2f587e50426139411982a50a96002c39f8924801700642a884e503ee0dbc0a58543003a002c2aa86048a97084c2728233003215440fb836f0296150c00e800b0aaa152c302cfa903320a3c1a28319072620722a5c5eb042613943f28233054a152c39f88f48a9717ac10984e50fca08cc15288190bd6084c27287e504660a9412b81190c090a960098019018615440fb836f0296007445e895b123e02ec2a58fa9054a04848a78a1e8a9700742aa828f07770e0c1a242338bd61f94109836f24d20c341bf814b077613941199309016e12cc4cf423384a2004c005854b00f208ca16fc37d262508ce0058543003215440fb83450506066400980c30a22078c16f881b104a22f4477893d143e051c1be80bb03d60d44182816d1b8a08ca412c73f11ea230c08c89de90431de466b481b924a1cfc48f48198e7e) (ReplayFast.packedGroup 6 0x1f443bc87650ed6057c0ae895d0022006c09088bf022a3bac95a816682bf287c0a9887e815b00ac3c880c3055611e4056815f02e50d9e1b38a250e8228821b3c7370e76286a0afc3671ec102b62a280090aae06140bf8017015a02c40af82bd0d52458c20d85b488f315140048557030a05fc00b817901220d9c15e86a90a1e059405887450e86386c50d42ab8f2200ac0c2817f055605e40488367057a1a9450942ab89fa0aac23c847709b615342a28181001200440bf8079078207842c485cc855713f406182230f220bcc2a6854503020024008817f055601e40f085cd0aaa147c22884750b120f022aac8770aaa221c87b83710ad21f543c087aa910f27fc25f89a08f5712b414e88be8aab23c425688e281871e442c5802b1286233c00481830022006c00b81730242225408a8755071223f406185548f23162c111802b063516e65038a0f0e6e28522c5c2230616162c2dc83870056233c49789890a8a155c651898f0d5619ec3c887ab11fa09540f591bd0e6a25b44bf844120d51e460158733130516e601581728b17088c18585b90b151b4631582468b731b442dc88c88da300ac0b982f3070e328c8e186d106ee0e3c3e687791b161e42427c0bb1ee11e4639b89e08da3328c39b88c48b17088c17988f1117e0ddc2b487cd117e0ddc3bc8d8b13b50e56287858a816b1ce44c1402b870600240c18011030a005c1ca836319460d14010802b0bbe458c05a43958da2060c0088185072a213a368c88f0f22221c47588f706ba1b4447881070e72239a368c8f706ba15142ab86df16fa1aac3684887a5b60d7447b85450aae172c35588f1175a1b461ae88cd06c21cd447386d116f60c147db47918f22223a427c34502964aac015479186c20d744278073110e4aac3c8810725b6172c44d8883142a288404c92d304c2483244dc5530a9a15142ab85e5141212ec4d447918a8a155c0bf86ab113622b43c881fd11423bda3c8c5df02fe22843c848ad82fe08040ff8ffd11431c5c3778a249137226c10081ff200d226e78181fd1e39213e427888f8306061443b8344910f008444390f6909f0e544274887872a088a43bc0090022005c0a580ad005521ae0c1818506be3544694834490c30d7c004818302fe005c13b813982723542368c009003605c408245b9870a1eaa19ec0bb1235054605e80da824705440b9410783060614091833d07320e5c1c9810706890cf6091832d8632088e0c08009002205fc974412382460cb42a280110036155c11186b102521b240908705226a1272111c1230446153400891308447147c008801b25021b4410f412390c221ac4bd8895022e051c19685b906aa1c3c00d801102461484094894314720cf413f837b0ef61dfc3be8dd70f661d243b187bf0d6a0b34396838925ee23f405d82231e9603747a481d702761c14437c675053d21ae19681730b720d54387873b02521484180886f115a27e44a792bd022a21ac489486f90de12ac44d486f86020ddc14e87790f9a0e3c128825910de0e243d5486f84a204a429085031236232447d836b0bba14b46a886b50c961ca22dcc01b0022048c0c2894115ca263c4628a0306920ddc6d887790f9a0e3c12c8263124e28842dc89610bba1ad4231486b84b208b2430c92f065a25041a7888f0a4204a44968115067a21ac95e886090d7223c1bb88f9192e09646fc48618e7624ea2dec4fd0a590cb62de8ca306e24b3c950875306de052c49885010012004400d810b02e20594047885710c20cb444a898301ee160412d88fd070a04844a18115067a3e8c38186451f4d16060478e3512e10cb633a837106920cb445c80f70602098c1c787cf0f664c1c13f812911210cb633a85010b6a0c0407b8349011e177c1b88553002e14a420d83fb09ce11342c09307065a27044db82631c6916063d887b30ef21f3c6c5838f04c62752196c4f106e20cb413f886b129227541c282630b02242a435c1470a3a3552430c8a912ee27b41318e351391215e00480172512386c05845bd9262002400d810510ae16f4435886f01e6060c0c2868310ee366443048778132026c47084e5137521be1a980f923ea12dc3b6877902e60d8c0088017018a265c0c18185017a362c6da8dca8b7b140434b8477114216f2435c86f10ee12dc435486fa61205ca430c17306c60d141c8886090af221c42b485b90b6027443748a19b5636ea443c01b0012041449888a1110e1a0c0c1817f02e6365c1b182730429365e17985530a8a06040b9875d007218542e58279224d221e450817f0d0613944438d97030606140b982f706c64ac444848878132221a450c6831b5a03cc76e80990136228427288869b7715140048697078211e26d6c31902e536ae2c28697082a11e2341c009002e02b427286829b47461c6c54d9d8a02162422086032521365e6cc82951b3928e651c89429afb362c4a44d5587e64952498c009003624d44988697021524d63a9803902e524c60048d55126a12dc4984d558a02161434b847908ee38042de486182e6041c17443bb8a464bca19ec2f705f624ba174c183030a0eea083c0090022006c0a58107020a0ba4090833d10c2223c08a8de7027a374a430c01b00220ba409088611bce04c46ec4861830205fc43082951bc20b146f648619baa0b146e9433d8036004417481210012)) (q (ReplayFast.packedGroup 6 0x2400d812b020a03cc7d9417f88f200aa00bc073054600ac0bf81832186181c875801700120cf4057402b80e6060411183910055060643f80730546154c2a28183003606140bf81070b160cb4415401180e60a8c2a985450302060c00d818502fe00441748887020e162c4158e05065b430c3c890eb0d3e37ac30842e982ee0044039832c8023004409cc07305460d7c6a885df00420ba2008c0ad00e60a8c2a285570b720d9c3358479131e0cf409c83650f561aac137886511fa060400480110036005c08280f31f56089c3c9413980e60a8c004818302fe005c09c433d80e61484151818302fe0cf223cc52100e60a8c0c1817f24960cf61b58503042a14b403981810012060c008817f002e110403c80b103c2195410b426f931219ec4974223815a01cc368822282bf0d24354412ba496219205ac51f0b1101ce039826f015a04ac05a812b015a057c510807304d223dc473888313c223142778e2e82bf057c095873900e609b44c1415f8e7a04ae039807b04da01cc95c823d071202b42a280090306004400d801706ce04a408392c502be1d5492588651306263c4b8897b09f604ac44a80bd023e36e4117891f119d01ce4598581015a11e40af88eb1166160403980ad0aa615342a280110aae06140bf83670da2041c1b282b70f221a7c88d818f10ae0cf444a89770176060408a84a31e8e3d2c4bd82c70d923d6219ec5570a8a154c2a6818f11f21cec45c833d11e123e646280bb11e123ae23c8581015a01ec05ac8eb0e7a02d2475c98f0e8a2882459c07304e623ac459817891d701cc0a5836b070e43da459c1290b0201cc056827306cf0d9c4c1898f0e6626222c0c27500e5158608a82fb1bf1137e0a5836b21ed01ce0398479872e0ba426f91670aa6153413c863080e702b4128827b08f2263c0bb892706ea23dc46289e11b1601cc3bc8a250f9a0c1c2b444798aa615342a280110036155c23c88fd0e7a1cdc48b8921020e04a40c78561062e23ec2c0812105f63d2a23cc27b04a223ac45988f908f2225247cc181001200440bf85cb020e0c5c03c81e2916722cc39e889491d7154c2a685450aae02ec0c788eb0022006c4b8873d0e6e273c4ed810702520c5c4a4812111e30bec08a8f4a91d705dc1be8d8b0ef61fac3c080bb028e148403988eb03d635bc3cb861d0e5e0e1c478858912d923c61ac870f0e6e0b0c4ae48eb919e1cdc478407386fa362c3bf8763017606040bf85cb020e0c5c0f1807301b9239e0a5836105d116e650985b912fd238e0ca921491c30d8c49542ad855a0832466c59b2109232e2e4910a919309ac87948ad8a0e22b245fc36f1acd22b62b8856f0e3517ae4fb869712b5117e2f58f1682b713e40ad425787ca117a08cc2570231159627e856490e7023c439483f86be47a23eac4fd107d104e2b8904a847708ec5334341882624f2159c37905650b261bc82c885871f54161416182960582168c31f05a10a260a68288850b0d04142453b85fe14ea42fc35910bd065e2b78196836f0dfc0db48a986f63702424c30f10912296291915b03ea049a450c523024e1cb244dc52311170d8c1c1886b93be459a42dc3890689215e49388fd0e76246a368c6d110ae263c39987391312162c4bf485786ce1cec3a28317020e2852368c5530a9a15142ab8a2113061cf41b3858b1411057e4ab815f128500ae435802a8d530ddc97f88dc8d070bd413f93068cd706040c186d08ac3158405f80bd1115158648580bb114902b605691bb015a328c0ba433d867a22e22aac27902f1030e28b866a815b155406192892542221c05684cf8cae16d2061c55519460e2400d80110aaa328c1c381210186221c35492a125ee15841c5836f0a02133c131874112ba22fc490811501761a0a267c01b0022048435492f70716133c45c891b022a0cf412c86839e963d2418d930523d51606445811511f515863a98554818715541b792a101861604341928910ae386c32b88cf12da027413785608d07155465183890186160444a888713121554950875306de328c280801111fa09ec97b80bb041e05941c3894322360bfc08a8f4b055e0c6a2c0c1710aa9030e2aa81710aaa0dbc06188571946260c1b8858104b60e2447e45818b022252061c55506de221c0c1817f042a030a2b0c8fd112a4bdc2b04555a496221c2aa8989097e259a2aac5550d06216c443887f8a9a151400480110b9a01e459a45558d06155413c887e8aab228492588650d0636744b69289119e209c3b987ed0ec613e42aa889b12e222a400087da915305fc07181fd1e2e488c13788fc9143492c43286831b3a25b494488cf104e1dcc3f684f90aaa140439085df11374a7c4b8485b873221fa2aac55510b5224605d8e251c31223e32586570491221e80c810690ff060c0bf8363042a00aa43bc9b501763fda3d5d24b125d1b461c486d08f2306140bf836505691aa618382fb12b9162e18b81068aab026446544798e6e22fa129c253071d08ae118822b20490a8e111802b015a0c5c083817682bf1cec4b040ad84460bcc015858b0f22030c05682af02be05cc15187370ea623da151c02b02e60404179815f10ee060c23c837322561f343bc82a3071212e4454898d121d11e644883770ad21f343bc8d7c855702640a9415f81de23c44ae834b04ba44ac1b987cd0f9e) (q (ReplayFast.packedGroup 6 0x5c40e083d5115e12ac44e43d5815a07041ea81c10e1e1eac43d84fb101e051c1d183a109a21e0c3bb917319ae20c49688951122a24dc472826904651eae4d686b50a361c3c0a383a3073e0e8408b848b0ffe200c3e2878309f61eac41c4791811e3b1a3b3d12308691cc61be888282fb0de408a80bb02f907060e080fb112e25cc427837b076a2512208c3a3073e0e8442780bd0a3a0ca43c841c1882202b433383b502e207041fe87670e62231c462837b12c51cc639987ef1181070605683fd0ece0704511873110f9070605683fd0ece0bac0e088c7118a0df449441c1873a0e843f781c110b11fbe39888751116218a398c39d07420702208c731114602b433383b5138e27144a3873306f6270c20889b88e63147c27f85890a5a233c42387ef0932044446184ff073a0e7c3ae8731081a387427347ef919e05c42288457111a02b433387ef11661ccc4f8488d873a0e7c09a8131026e223444a906f11aa3ee244ac415007646649168fc30ae618fc7e0488d873a0e7c73291991d4d211e446851f112a229c28f858909fe14b4467839d108e0fdc206840f22d626b436b909f0c620f6c46988df9e9a39bc0678eee91a7237c13688d291bf0e7409a8eac91a70e743218f651d26033c7894847908e0f6c4d64847914e447c28f858909fe126c2d48e7f2262211c33386d3031e22cc97189f1097e2672468c3630bf201ca423c8cf09fe05c41ce8427108e0a9428f916b0cce139c31880670a7e18fc2e68e20914f147c2c484ff0a5a233c2058415218226b424688a6919f26ac25f86671439229e3ae88a711871fbc3998667076a23044af888b13b9229e28f916b0cce139c46680670c7e04d46c647ef873e0e844f187ef118d226e0f1839903c122562af9166911b12344d6488b86f6213a3c9d0d709f644823b3c793110a13e44e34035806a173207fc3690eb103ee3b380fb1146018c3b380ff0e8222ea3b3c0ff0ece230c43588750e6e278c95086030e82275a422c51f23ad1d9e07d88c3137110461758883120d0f5650284ab136503fe07f80fb07aa018c4c943d581f60f5446188a30b12147c25588ae87ab03ec4dc85890a3e12ac4e640ff81fe1044094884507aa0e7c1d080770956222c46188af258a22641c4861d111a02fc00e87670871222e1b988a7139a04549628389112a2432208c4111181211644988c31295104646189dc87ab2274461899881ff2874290820312b2275c1b9884f117503ee1fe80fb01fe1114405417d908a0372080c3d307aa14f400183c081ff222c44d80fb919e0ed429083fd02fa052c281852d11a2114427388d301f6189c3e5800d002a238207dc14b0a06148422884e7076a20744f2872f11321b4c1988411020203fc07d88df0a7e0fec00688e1824244c424c48df8d56235e1e087d491a71d4c95086a10bea192c093881c91a3148495e88a5110e12dc468417d8a424af40be48d19222272c44188aa8c8f0f4c93b864682fb22940be8859109e21d2467c521257a229446788af139a220c48a48cf8a424af445284ab110f221c44e48c5918e213c4f148c386ee213a45cc5a91cfd108e1df83bd0006108a459c4b7097226ba427c0bd109d22961ba83771119228605f925c913705f443e46478c4e20721a0c5030296147c3a992a10aee17d4093881d0c4e060c0c0917d06820fec3238394912b02ec422801c9117492c281863307fa148431048879206220c4cc476f869a0c043b7883091070304427487f822a05aa438c389042121ae1c5812290cb140429648618eca379242bc36f042105f61ce83a11c3213e40be484f873e0e8428e912502d920ae70d836f02e5203e28e89cc9017140c806416b828e0e8c1d084d10f0605aa3f7c0bd034d1eae05e88748f2713ec27b88708f2347f43e44759870e08423aac755017e02ec58e4755981202f4561474d8136335c05d825b1fed1b961af83cc8dab20c489c89fc8da30e841d187c48d8b17e402c440587e605b43bd877f0fd61d8c3ab840501b20f8421b46a985ee0bec61c468d8a021c8a22fccfd08bd065e13381bc80ff170c0c890c3032e01fc0f8868d00b10336121808101991a3e32a90fa8d17105442642c9869e1c3c1bb82fb0592237a342c09d03d609543ac885e8cd709540f58d6f0fde217a308c38306c6142c2c045eb812230fa14cc29901e603dc53b429994b203d461e418d853206322dcc6650dca46520c6c6850319002600488e08b1700242f54581801221aa2acc0091115155e004889a8aa70024450454d80122292236c00908d91516004896e824f002409344df801225d224fc009130d0bb600482ec84230024108400b8012002a170c00905c1021e004808688f3002449943b3801224aa1b3c00912490cf6004868a865b002436a42e980122402171c0091c4d0a8e00483b284df002447a422380121b120c7c0090e99061600488ee8307002446b41818012234a0bfc00911a104e600488c28257002424f410f8012203a083c0090d1d02b6004880a80e7002408740598012156200fc009003d00ae02c920080370b8c38f4017826204f47ea4011826204ec7354009827205dc0568073054600ac004817110c100262a28557002e041c355801100e60a8c2a9854d02fe26244c7892f04de0c14826831b0012137c44a838511fa063c427400980e6) (ReplayFast.packedGroup 6 0x1eac00c4329803214541cf83a1087d03e600c84bd01f106e61b182e081f3006429f853d0ab203c416c84ef073a0e8407c836305c227c419492170bbe182c30488f303722712194c2d9003213bc33a8181081224fa07cc0190a4e14fc29e855901e20b64277814507460e7c1d08a2706461c3c07c87c901de1d5c21a861d22ce1f9426d84d30a46223423a810f08ed0c8e4f180f100321cd44ee425f8a0e041c38d40fb8d3e06ea078c0fb01e2199c962825f06e20e2447f888312e503c607880190e72156416c84ef028a0c8c984888b08222292191c2d9003213bc0a288c70822278a0dcc1b90805097e333889681e303ec00c80f10a26145c44b8667115d03c6191845301f6129407883290e1e03ec23f866710b2162c12f897881e31b7c07d845306461294387874710a620a400c84af01e212c444b88c72612222a078c2d912fa1194502877b261203c43b284a08963006429c88dd07aa1dfc39887570b1e200a257c01912e6278c98488a4894b0b6400c84ef028a0e8c1d084d10f06129433392c5112e25cc1c48894894b0b640a2801909de0e841d184d10f06119446e84a488cb22bc6fd89cc8647114c07d82d9003213bc0a283a3073e0e844c2866713f6144c23286b5023620042458a230ffe4c243b287c513de0c8c8fa43d58032144c1d1839f07a9119600c80fb130a199c4fd851308a60e7c1d087e51176187446e876713ad114e07d82d9003213bc0a284530e1e119410183b50d66144430e86d10fea12bc42386cb259112be00c830f095225f2250c9e702ae24da232c2d901f6114c387801909de05144a2866712a2252c28986d10fea1fbc05e889288a70064229894512c6199c984895109422532229c39f07421b2c10186b32382144430e845308ca288c4f18463125210fe3cc80c1087d11961da8019051627ec4c29309094227ba145c6cb0406136c14591c10d66189c311818324e60162145c28b1b65114e44b88c711764acc326930c81f700643a2873d01f5097e9628389003212bc44340f18d5e03c41b4869909aa134c2ff85f509b20a8c19c86730e52189c0c1416d85461cb207dc0fb02da097c00c845309522812229c0190b1612a44fd425f896200620b6d2c506620e240b68b571156244439889ca82db05b451142398d9a1b0c02c40fb8966006207cc2d9028a0e8c1d08792803303ec00c89e901f2128c4fa401981f6006450b84651422162c505930913022d5c1b688e904be0cc434b833322ba141c35789390b0a03e44fa82d9116a0ddc0af89530d961acc4e881191232114c1b389bf04720bcc32044538a0e1c7c38d83330c1217e4196846d08a60d9a232c0fb10cd102623287fb0eee055a171c455141903e607c852301f61cb41c4891901f622d407d873113a105ae39788d906620b8c27385d50e4103e607d86db12a61b2450886d70032285c16c839d074205ac4f484f510c621ec09380f912720da48ed818109be23a438e850b06ae177c4df809f0812471c3f840f985b213d41a9827f0cfa0be407c875b08c921fe13f82f9052521ee07d862300f5218e07d816b13d203ec2918019142e459c4c086db12a61b2450886d30dae0b643a0872f14160cc40c184d70e3a049c33a86a313b224e20b5c6d30dae03ec00c8a170a0e05ac0c1871b020e213e31184d682d703ec00c8a170a4610744c086c910fe284200cc0fb116a274407d886313020ddc16c84fb0e1e05141d183a10a3a1f140b5877b0f3224644278a110712044407d92c513ea047c4a986cb0031218e16c84fb0e1e051407d83a3073e0e844278a110cce27d445a851b0f921f143ab877b13a223744a986b30c3a10d2427c0fb109e12b44fa480185b213ec387814507460e7c1d0880088cb0b641ce83a301f21192427c0fb10c50b6607d82d9109e2844433c4bf1349213e07d82d9116a0b6407d89d105b203ec427873110ce246243cc30106ee368a21fd123087d219e07d837b12a61b2c231807a89db07c40f7924c87ab047c46e916509150b661ea84b3097a12a443c888110f6114433383bb10ce0b6439e888485b3141c34b86af05b112c625984a913cd0f5627683d5113a12c2452c9cd0942272a451c1270aa6269c1c485a50c61227607d88a3111a22740bb48a38a1e155c2ac44b193e612c425088a3144d0f5627683d5259e12a4451ca0510b205b43a28a2287ab13b425e84a9144e0f54500489d896612a433389e689db13b43d5c4bd0952230445786670f5513b62768735028e03ec208817713ba12a433389cc912b1e6447f488d911a280425889e6911b129c25089f0894b129444e488b915e1284455487f8e82282a43ec36712461cc44ee43d58a12155c1ea8875a5421d4c2fa81070c4e2792431c8630e6e2602431c5230e1e03ec3998a0b257a459c1da89d1123218744a98379017e218c07d88b50a3a21fa431c0fb073e0e84260843f0ff21e0c8b988b490b32814333899082db148c07d8a17073e0e8495e889913c624a4452861d118e1454060843f224605b2423c9d710071454401480f8c4e2262401c39f074210d23f7c39f0742145421b47ab8e7a225a1eac3d50e8a1d0c50e455981f605da168c2d1059d1076283855887ab262c39f8984878b18ac97541c186de143c20e8395008a04741e28579117d03ee0e080fb07aa25f4255896887ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f603b80dc82b71484101815b00ea1db43b987790ec608d4398415b840602640ad81e7175e2d2c5b2817d1705031e2c782b3018e0bac1958bfb161a136403a876d0ef21e6468944d989f602645c7827706be48ac68987990ef61d94418831318910cae8e987730f3e1d8c3b6877901360d6c8b5861d06560f9c11a804d180a162c13c926906be2e62026c51d00990cae55f8b19017e036403b8afe85b30dec4c6423587ce1b3428e8c05191a0df44b2415b83ce2aaa063c58f06b613ec15980c70e8e45ac8e9809b0c3a1dcc3f682350bc61ccc94f8d3e818f031c2c784fb0566056c68f8b0d0a4226b410186b5190a344c1bd8115017a1b5411782d882b7474c3b987ed0eda1de404d835b09f614848b582030c3a056c11ac6cb165d056e2f186d1253e131c58c91731919031e2c7835b056613648b5861d0e8e0e0c8e9876d0ee21de43d187b50e922cbc60a8d6106fa02ec0b38111022a32740638c5b01e619ec182815b053e2ebc195835f246e094493440c78466031c12882348e93474c3b987ed013613ec39986d1182e2cc4263874c8e8f347c3998d2089b3163c15984fb070614844d682030d6a1d1c5fd8b0d190a0df405d811502ce1b543bd8c490eca004c13984d88e8f148410184fb23a6026c3b687730ef21d8c3f687470e632afc597825b0e611d1e36684c70a3a1b4469e4731957e488c58c46d18bc6101a366ccd722e62f5216ccb8f05b23122365cd3d0cbb147405e804c8b1f0acc2c78063150a197451946af83d60954103467384ee48aa32ed16b05d6187452783e70b6e2a322c7c2b315261ccc54a8521135a080c35a8a6514f201dc519858f149e2a3428e8b910cba0984520465d84060b64532832314b9163e1018a6502fa29e22c5c25503d6217a2acc2e902e5153e1bd81150a9703d435f44378d9e026413087730ec601dc06f4405a17e01d2174c2b302e20ba21f3c0bb017a3012174c2b30a960bac159854b05d2110457880c9198e14745f1837d017632d403b8e5705a609441798b730c0e144c0e9866085d3152c15982eb197e13dc2a5863315e2051c159850302961c3c5f180bb080a032466387990a3a19ac1f9877b0efe2dcc3e2875704ea113493f84371ed218743d6881d0cba14847af85f705d2139c1f391aa880b2f8c1be80bb09ee1a1465a8cc716e601dc3cc851d05a61dfc20282510eae023c93f861d0a521cbc40e833b070e1ad48758c71064630d22a5caf10566140c667854b0e6633442908389240604a466390ad0c3a31c428e80bd0d6a45cc191877f186a1d8c3ab927f197e403465a8077232e09848768b728a97333c5788be30e6633440948c71196a05f612d807702f9150e1ce8cc68a730dcc5ea452786f227f2289c0ab1c6d13be805823689bf09641ba81eb10ba15a226dc3190e190b6613482d889b31b3c8e98b8e89a30c4c2a144af862648aa159c2b302ed129e1b98ae085e709743d242b382ea0acc179847900f5128628e8d3a88f3024462c8b2d04e24af423185110d6a0c8c0db8c9a85e70acc03d82b31826032413c82b3165a34ec3cc80bb1abe024462c83550e1e05d41b0922b05e606dc596837d028e326c0928b75095d0ace0ba84790566128413684d88943358c136836125de1cfc6b242b388f205d425084a709b209441cc82730e7213440a3870f182a2ebc4da80bb06fa0d640f5877f0f4e08dc30e87e50d660afc0648c9d022a0acc7a544d986c24bbc268c7390e6a3582253c739165d12865998c191ac61cfc6b281e7176604646a0447982ea0d8423c84a7094209c491584630d6a145c1b092ef036e0c4c39a84b1993e0c8c62e44a184e24bbc25044a784e20d8459985172456118c35a81b706263284252c32318bd11e60ba8479094a09e439a84a70e6a051c3878361136a02ec1be85a72456032417981b70626049464f8c5d022a0d54257c27f07aa3d22253c5a7182d129613c85a709431cd4598447982ea0d845998c1908f22ecc13b92ef097a359223cc9b50efe1d8c05d825501ba01dc68344659556095455f445396ca09545ea443f8cae4a8221ac50f0f0d104695081850c9a1026363881c87ab1dec3be87490f7e47921cec51d07390e8e1b6821087430c64465439f80d609221cec61f04250cde1b1854a865315440ba43239c2a45ca16cc3150e31092e0f683890c5609ac23190fd049619bc2d5826f119106e626f8545092d03e629184510a0e1c6c39086a106620cdc2a992df0e5d03c62be83bc803315641c1832905b20c8c07c80f10032230443e85490a9e06e2194c3290ab20e0c00c873f05b20c8c07c80f11176189c31181b98372154c44643298ab20e0c00c873f05b2187407c839d0aa6188c31689d7065224721cec0190e7e0b64191855901e212b44fd86270c4606e444642d981f215640788019073a0b641c187e50aa611b435a839f0e7e22ec4fd83d512b10e7e4608a0107aa257a16cc3230ab203c400c82d91eb6459c26987872566177c1cf89c513ba20ec479439f8ab20e74191916709a64acc2ef878701f20e0c2a98f5b073e006416c88e5137a20ec4e6439f894e00621cec3230ab203c400c82d9073a459c3f284d30a46205c95984790bbe17e41cf873f138a277405b88f2873f006416c89c313ae20ec476439d89ae0c8e00c832305b213bc0a28411118e) (ReplayFast.packedGroup 6 0x21c42b082e91829081e026815505b202840bb8235009a05542588871068e0da41b684030742098c1c783270e822a541038bb088071f3c3b28e1906571d0454a42d98e82348211ac0a106de0134131815502ee1484438874105b1055602680a102ee40640aa8d1f1a7a316c11a8a930136386427c87730fda4a7c2ef91550b0a19d46a789d90252327211acd1f07e64b3c9508d4f165e177c27883771b161dec3f58403075e340a0aac0a102ee01341958263025208d4642837302a908d60bb80a1009a0cac11a85010da204a480c87310a7204a4398826309ea0e3c3e687cf0ef21d9470c84a68a73098c193837314ca2d94103ce19103e081a11ac263025214e40aa812904c6406429c873109ea0e3c3e687cf0ef21d9411a8e1914650cae050817706de21c40508177259e1d4c33a804d2032098c0bec32b00fa148409484f502fa0d241c787cd0f9e1de43d9823516462b8407b868282fb13d45e28acd02fa30aa27ac2fb060230aa174cd61060e0dbc3ac8b2f193a02ec0bec375022a05f4174816682ab40646248a85069a1dbc079830109ea0e3c68c87cf0d2e1d94947815502a512c62b0804d0e822a5460b889116610b66195836f0eb22cc460b80bb193e0b64258817d05d31dfc3bc86b50f4e1f341748728809b05dc0508cbf0a862bc466380bd0a4221c4901834706de18740268a6e8a872f8c6678cbf0a862bc226bc62b09ae4af426984630d8e1b043a3818324e5145628a83f311411d1e1518f56814f029c00f4731869a0d2452e461f8da20e241b7814b1f52187c3a992a10d121a5402d8367120a1acc0a1828f1ad20e5230fc36f0ea649d41d986890c3d1b46704849f1ae6187e1b386c71ead165608c8cc689bf187c26f458f8d820d9a103c09d0bce081a2c5c58f0b150bce17985948d97232c15145b784de196a2cacb4b04b22dca2c7c25d04c2333a2c5cb7304c62eba2b0c56117c6098c60a456184b2096c66745599346469a29cc3750a71129658c89b518090f9e58689b517f501f61f3807c8567305c5d88b31018634820aac155013a026c5204155971e026454240a1856602840aa8561094a358c2ac84a51ac6110412882551766181c33085cb0b151296128826304c2096c6698bb318322ccc1af89ad107e49a435a8d410626328428e84a48ac30acc0508b331a8202f428e85610b17359425f8d068ac304a46838ca100ee47fa168c22f21ea05420aac0a10566055466982d104c609646b1855985d63062168c0a102aa334c69182b316660ddc1688c190a42480c6a0861d017a14742ca42d181422ccc0aa8cd31a460acc05d837705a20e1c65082fb022a13be0be81670d6a1dfc3bc881d0f4e1f34174c61d09dd0b4629080bb0e5e18742db8d4082fb0ddc17d811502ce1dfc3be87790f4e1efc3e682d082ab028469182b302fa2ccc1748a97013613e40aa8c1922d60bac30e8d631a82190c05e851d235d0556128837d017609545d9835f24d2328408a81670ef61d940aa883101de317c1898191102105f60508d23056605f459942e982e20aca0bed16b02e2187454b809b1a8202f4026831d1c69031e04d84048143031c15980a105d21cec1758baf165e34f412e83771b1602f4681877f0ec605f22a5c0bd1645136e6c58b9887430c1c1808c5c85d3028406382b30742148417583890e760ba485692030b461b043168d0300b2172430684b71a9e0cf41dc81950b05129e5198d8b15190f2e0f6826717dd0e8605080c705661484175873b2406347c69e8b2f0c3a02f428e83f306ee0f2a11dc377094d056e69e8d8b165d028605082b300c6031c159815b0e7630520adc2e904b20dd41a781290e7634f4681823b1939028615980c70142056a00cc01910290b2600c874a81430b24050854b0e6e305c69f866b17610b2605083a117f62e3c586825903d60b221d0c32b07422afc6028b4b1b16136695b8d6e87430d3c1d042c981760b240948c848143028426c84da8a971cdc69044db8e6e305a26cc32b04b21cdc5988d3f0176147416980771a0912c618382fb193d02861a7832b01422fec58682590252321411a843785f6366a050c32b069e03241d08abf180a0f9c1f98d8b0a4204a43be842b024a2f543df86b50d8e1b0417d8115115209bc7a58bc50dfe02821d0c12904b20cac1d082350efe1de43b187cd071e0bec63d911519190e8612c8b1915c22bfc11dc2fb00ee0e3c6de8d7082b7031c15982e90476056a195c37706ea2afa174c73b0e6e358211dc73b069e347c60a8e1906ea09643b287cf071e04a417d8c9c82b71cec1a78b2f182a0df405d82590252158411d40c785d21564063815b00c60aca0adc2b30b1e056c19589ad0742340c25f8d6087431ad427d87331a7e2cc428e80bd045e2ec41af883f04d20c4c93484b086570e0429089ad04061ad41d08d3d1a060cac59743a18a4245bc8b58367135a172410183a1086e0cf426d4437886e43e46768f9d19ee14741bd854a886f079c21b8b9917462d9428e854e87432bfc25b83a116450cae64e851d017a01dc19191ff18b60944009415b8b1e0acc0ad89ad22d6044c40b84fb06560f9c26c8733182a34f4681837d0a3a1e6403b877b05a61d9412888310466316a26cc3e71ac2305c69f8d0504b60df428e807705a50b6660b82d9193d0cae5988733165d)) (q (ReplayFast.packedGroup 6 0xcae19587430e8a1cf46b6432b86561cfc39c8cde8657336c39a8cdc85af0cac16b8aec865702f405f8ab4864b148c95e430f824e269a08ec6a702390c0e228849700de475a179c59f0939002e285800a85d30d9c2a642d988a2148c36483bb134e438424b42d781762f82159c5750b990ab6661809b14e102960a684f2811b0234052801e854f07c410d429383da216a106c6d3041a0a3c7078126841b14f42a0853f051e45fa105c0bb017a300a0d7c20d035e082c63a40d581aa2ca211dc1130e5d08461318259184108360d7820c841f303405e8ac6841b0c1c1808c3084170c1461341b189aa1bda0d7c2ff0d51064e30685fd00b10236046801e82fb07b4133821482b7115424d41438a9214f4358411d87723e62046c8bd0119029e0f68267014d005600a845724990396002810b0729029e1b581928147028c05340d58cfe19e4569408b81162cfc39f8b3c81171ce439a8b3a8107085410c856f244d00a6292801b82ea002600d825101420024026850f25661d4c3c38f5b02960d8c93480291b5e022c6b482ad0105022e026800901420d8c014838100360944934850f0ea61e1c0a583950d5a05f2014c0a1009a0d8c004801b04a249a409280e50a1e4acc2fa87530f0e3d6c0b8814b08ca114c105837b05fe04540d7850f02960d8c1ca80ef023a1ab40a1802907220c4c0ad834503ee363c002808b021611ac273851124de034c06a8ec880533bb47e88fe1097e12e401440e58012028400d8251009a3ea428792b303620e5410680e483630024050801b04a201343a9850f0f0e1ab4072c363254603920bec143068a07cc0be41af9ad246fc0d886b88037028402680090ea6143c959801b06c606bc6d782ad04e23d6c3c38d69029649a4041c1b1010605f602680a106c636bc28792b30bea1d4c231817d0b3a01ca0d7c04d014200247ad850f0f0e006c6b492b30ea6052c8df836304f249a40d881ae84170acc6ae41b187220c4c82141af84f21ae20aac32d08c5006e026800902e2055400d8a2f08f105f613884630c5611bc32f888f2192226a0aac0a1009a00241b1801b07020f320a8c00f0006042a00dc0a1009a0d8c0048395003649a40b887530a1e1e1c35680e52566049402680a11eb601f40648f491ed22dd432a82b30dea3daa072c36324d20c642e590f10e15006e026827900130284026817101ca054428792b306c649a403d8009072a023c1c185810a22364c0be81af042206c400d815483671ad419141b1817a049436680c90efe3d0c7a88763025a036200dc7530aee143c0a585fb0e4e082c00d8058835f06cc03d417d8366084471a837b193e1cfc64e4155a2be09846ef415181ca169c02640e5809a09b40508009072a143c959820f0bbe05c403d839307320944047807d01b61d7c3b087790fd6129496c83e70bf206bc072817d03661cfc43b8c1481cb143c95987530aee170c151870a80130134004838102ba05c4050850f06c6160494184dd02aa03940d880a102da0542108cd3d0e7e34fa0d9cb2f0e7e2cc2072c0a10a1e01349418381256615dc0a583630c2a18b435d87e5054e039480f82d719a90556287838102960d8c0f6883f25fa006c072815482db143c30f4009809a0e0c0b6800902ba01340b880a10a1e0d8c2c0928309ba05440d8c471089210820bec17d1ac106be95988d124121caa004c0a10a1e052c026836326123ea4959800924ea13943a985f902b6042c002882503ee0d1480f830f044606ca0b6c04d02e202840b6807b22be1cfc6908b31182e0e7469f416d8ea61a5428792b31f52052c1b181e700b6185490485d70fca1acc0d8415b802a03943ec415582962e6c97e41518dc216c46ae404d814201344158173014205dc026928905d60bcc03e80c906de1d640aa81512542056c1d0831b099e3d8a0adc0a102ee0134175807d01920dbc3ac8521254217d43a986a50302070431387290b5216740508177024a4a2417582f30b6a195c7a48f651ed63d9c1ef90f882ab05440508177009a1d4c9449019030a16fc0aa825105e618a40d79127073e1bfc2d7415582aa02820a8c0a102ee01341b79289197e2dcc04e8cc715e2054443882f282a302f428e906d06e20842026c16d014205dc0268151165e34f41bb815b0ef21f3411d8d61060e15a42728bae847740642728c5b10f22eba103c30101e617c20b6c20702a201340bb80a109ca05b4195874104c634fc598931f176108d604c8e3482db13942908263203249d40948731047608d416c838f05262d5c2c283310bf205b216cc23b04c60b6404c82e91c6a2b3417a8ae085d3313417a8c8c85b32d6417a8b6485271f343e787d30ef21d943b182930132125406d854b1a610a4e26d8aaa846b08ec52084a714ba29943bc92ac840f054413180a106de01340bb887109ca1d040aa817d9a7e2cc45d88119182d05563a9867506de21c480c92cf02f905460aa8a6f199e01340bb80a10a4213942c58b730132331c5788e350a3a02f40a88371045e1d7c39784c307510556050836f199e01340bb887109ca2bc45f1859516e501360bb80a1009a05541038d1f1a7a35841f982351526026c70c84f90ee61d943b187ed0f9e174c2038c150bbe1404290887124061c6c1b4836d0c5e18b462d8baf020e0c0c2b48d4f064a0a4a11ac36f0a42) (ReplayFast.packedGroup 6 0xf4a33ec84d08b2198233bc1830e4110263138408868321d41a0424b86be092a2f3c57b255d027e27c85e7013e209c92c929e8ce70db430585710e4518ee84883eb1d7501ae035863a8caf13344d8463b8b4a447c12445b182960dac14941558d922072061c3650185039695085ff1c62143c427836f02960e1c2d8815501c915ae690873f1a3d06362b5818c8c73046c08b8ada8b63213c2d8846d8a7a11b230fc61f14b603dc541461f81e603d4623446d8c4e11b22f8c30106920e3a129c34b06ea094a2dac4a90011165654c873515350a261af867283ef1674221865e8037149405b84a900350396236862705120b840c1914922e203940fb458b97ba1cd45ed455786c220620aac84f02aa17fc390452784c22de228ac11b0a4d13a618491b689ab10d40ba424b84960a4a18ec31d0911030e0c8817c816f13a405b80c3258e148c95e84d50b2913a63338515016e155c31c83b50be2145c8b9877b0eca13a42c5873f0b6913a610684e90c76187c39f92d11729187e9688b928b6b1ce42758d2e8aaf2c4439f8b128a0f141c97180f88a2b0c94061428d88aa36ca05bc0c30a4a02dc2918389258e0c948cf872d011618b4317808702e902de10680c30a4a148c1c492c7064a467c396862d0c5e0a341958087016d0a3606183250a4a148c1c4872d0d6a4b1c1da84cb051a13661ae831319a9135e8a892cc899713ac0ba44bd9742178c5ce42f185f62b9a0dec2f1037902de05b84bd16761d0c57940b78e8a1cfc6658b79016e29c225ec517076a12f43b6877922e631cc3a18ca8897b12f43a18a99104e2eea25ec4bd13d5107608a837b0b69060613f84cb1c19030e27180c30cce148c1c183b50e5a459c36b84d717fe2f4439f873517fa30043118181083a021c5e18bf910fe292a26bc4d70426138a26bc4e3076a199c061820d0a2a12f426b8c25181613645a84515958e1cd456244b386c62062061c4e3041a199c29191670c3a030c28a8523083a199c25945158a2a09540f585570f2e2c5439a8b128aaf345c39a8d148a2b367c5cb40c389c6030c109c5570a1e4562061c4e30a46459c30e8667041a084c12a80c303d6148c8b3861d076a199c30f83790a2a2c8439a8b1e842712f45cf8213155d18ee543873f151117c6644873f0be118e639c87351a5518c6413809f22ad18a63148bbd0e7e2efa314c7390e6a2eea146c5170c5218c439f828d195518c66358323195918a628b87390e6a32a41918c668c3f2b9c39a8ae88427145c109461596be1cd45b045fd96da1cd45b5437f86fe0f32275c50f0aad13a6274855709d5162e2c5850f1a5917c61da8c8a8b17155c6964543813a2a8226bc517097a150a253c35b094d12ee25e84bb160908ae26b822984563da41148f5e836b06d424b44d7a0d240f41138f9280ff0c5c03f41998332162a1cfc353073d05b626b816c8baf15bc347432b865619da014c20d0051065e0f681968ba709a438c422d85ea08b2161c34b05850bb60c282ec8a671bcc299408786de021a26ac7430e8a34aa0c0c84f06d216c40c084d50e3a17fc0c18127141916d607986be8b630da40c0871e8b5f027412a92228b2b330439f8cc28b17162c5f382611685162e12d825516ed111e8d0869d00b10666131825904ba2d3a01fc199008600fc1ca41df83be47840f243bb87761202152c59f092d0a86154863b042d08361508325041a138c150826903da0d7c292880702ea2fbc126c5fd0b010836292844709c60a841348511041a0e040f6835f0e9e0d1441f831306be09a49348381263a0932106c35f04d2144493481ed070220fc18983bb22d20a940e285d10a4608340b092e48af7188c2c0453999561cd4654420d8e5a083439742a1854214e4271852502ea09cc6e7851303e206542c0453989c60a842928449255e032413985390ba202ac0ba4561897612f45fa42a189c60a84957454b8752302c05e8ac48543032415044218b8e0162150c42109c60d7c934854b0b36385c21084e30a4a0a841c186230b8e154a150c51106be18c41c1853903e20e6c2b082a10af5152e21084e306be49a42a545818706154a2a5c5250a9605d22bdc51106be111c29183830e5a1744972820c8a97108427185250b0215ec29cc35f07060e6c29c81cf0a9516062718525084215842bdc52307061cb431386d304de110c33044b3897a12cc68e45618a220d7c2238523070617441cd853902c20c4c9768e0e8a9707c46fb4543a2e62f6a29cc11304990a361918c6881530a5c7da408d83da02a40f68807035a0d9c146808c8a23008401685df19f513d633e8b2a89e715bc34d42a7a4120a9a278cf7701a23c8a26ecf772092034c7514079832220bc875403788a200dc26e8078806f00ec01b8474854f0a9c31844dd80c2019494041b5836a1262159d11f0566167c0f242b383ca0acc0ee44db87d61c4a267c19503c111c605d847089634c0c02c42398e1608e438644a786aa297a034c06900be0792252c639027e04f4730447989a613742134471817a3032237c14d0f1d11ae920821888cb268c90f445386322862215c0bf162d08e62bf8238884309cc271440789aa06c493d84968807086c2bd821487cf45240c943bba5da0d121d4c0bf01762c7a1d0c6071f990e7e13f80f30f390dc61f783e91d510d1e1f980c10855))) (q (q (ReplayFast.packedGroup 6 0x6c65b46a580362d6a351c01b18c11a7600d8c628d37006c632469980362d9a34ac01b17711a4600d8aac8cf3006c5da466d80362eda32bc01b148518ee00d8a7a8c5f006c6a346298036323a312c01b14a1185600d8c128c27006c603461180362f922fec01b183917e600d8d248bc7006c58d45c58036313a2dbc01b1a8916d600d8b388b2b006c685458f803633ba2c5c01b19c915de00d8d088ad7006c61f455d80362fc22acc01b170913be00d8c6122d604440568c6914be31444d685a304421e643bd87650d9e01d45ae808f06be0a9e13982a685570d5c155431186221c2a088c01b18c205c461b811106de21c43ac8bc9185e0f1617d811506ee096405d84ee8223006c6308171186e0f146338129185e0bec08a8c69069e0ddc0888c5b258e2f2412c80bb1bf1044608884a318a9044600d8c6102e230dc1e28c67025230bc17d8c69069e140c0888c5b074a07bc12e8bc916ba16c428b836b03724b8c471411180363184281814b258e1b242288bc90176044462843c5803631840b88c370e6e31a2195d2b90655065e1338197078a4bac2a9836b06be05ca0cbc559070a0dac0f6814b2292099c975819706ce469c0ca88e30ade184a2acc559032d15362ae87370a99157654e87411535154e0f692f921e5154624c920509350b962b782e48a2f145c293449f8a02127a293c3892159145e2c792b883970cc40e544f580ca4442271c737160d12ee25d8acb0cf22b5225dc67b09e90f9e1f3852719b5025e00d8096895338cc12940d581aa2cfa1f3c26304ba2eea048c01b01210cbe5d385e50bc62e3211bc2750b6d083e0a383550e1e09fc1978da883df09641ba8d9b19c501ee00d807a8327493c92d416986ca064439381932429022e0f6826906be01246ff83e68053083c05f80bb1641006e271801b03de00a4045856b0cce12a2014c01b0d3200a42a89158805305a401484ba82d345641b08383011605a41e6855282d3022c0b482370ab905a612a81690c3a4abc25444bb81161852215c7e716e101a603481de882f0bd42bb408b8116138a199c42b157905a64da80bb06fa0cca045c08b082e456206dc0bd01b63e7c0b444178cce16d219ec62d067a1b2c384408b8116138a12bcf8f0dce3e5a045c08b03df456427585b483672374649408b8052022a05bc273036d022e05b808b070618a40f785950b6a02dc28b83b50a4606cc12b41ef8a2e4b4c3b6877922e6095c1da84a88083085c10c858303de010420b80ae816f138c34c80b6836706cc39640b7a2b202dc11bc325095102de2718361103200a42e284e306c2052c1c184a90a4602dc396850d0d6a12ec28b858b0a2e138c1c185230e5a1ad4957861d0522335c11b877d04aa1efc45485fc8b170c8c2c542378a2e335c1be80bb0efe1e9c11b91b903d217e41dd83f1009d12a625480a0805312a401445c58aa2138a2bbc3490ea10a369628339051a0cc436488990d3a06c434a871e8473189411c456b8c76319c39a8c688aa72b5439a8ad28a87467c31685528a730dec1bb8c7489a71a944cd404f8a3a013a1a0c80d0681101e944869a865b20b4607428f8a2e0cb2146c6c30519090e2ae8bc6837303b4147418d83721c82046c243011905362698406802b053400a416b82d61ca2017c02f0319117e22f80e28a4b15dc35544cda0fe07f4824444f80b6210a218c5430e4a2a921eaccf90729095e29c873f0e7232b20d3c35722ae374200dc2910036149426c81768223148c24d8497090204441e383f1034d084e2f1929e841b195c26682570861040e2288102803712a400d820d09c61a64050401b84260ff400d4213841a028410983d50ad5084e8bb844f0cd9083610682128b2b165439c862e841b138c2ae82b10419158612a91b8841b02dc29186110cce08341be85170c524abc66b80bb03d60954924421389c6199c271821305630d7434842138426022a0dac2b10369111e8d086c9101e2264311844700b21714382455d8aba15843518bcb0cce12a45e246a38ac2157439a873f179a2f2434ccf5b003515862ae8bc10e8a1d0c39e8bc917962f34151801a8abb138c2b0855d0d321ce433384a918291a661ea866709523062257c251095d1a4618992328ce31524871463b8e7e1ce4635428f8ce20a3a318c313057118be2ca873f153917e65cf8735174116be4cd8a3a8a9b1cec54c45478ec616ba1eac6990ea64562112c147022a0f540b38227044a1ef21d2c3770749143e1be92848a1709fc1bc86ea8827104c8da85770cb51286904853d21fd0dc61b8863a88db01141e0401180223e8409a8e608767000c08242a38a16180c38d86891c360cc493a884f054648a402c42e986ae18c20c1c84f08da060a171c4510901002e00585f90c120ba4093869105c5002e2858d951212002c351862f0a990cce3ba91b8865b146c25041f5871249d419683b30666143c1b381f500b1143e344915c865b151c317874684bf1f3426487a0807f0dbc28792a7007d01ce4278463257a134c0394183909e097c08385ff065a060a352d1231b511a7624e81b10a8a1c82283c4510a0d03e61b680f90bf60b82196c32d23451a3e28e868e8d371d7401c8689030616fc80c831904f2449c2d5845288ef13f423b46018c02198234bc61d10351a3e30e804e8d074c8c8fc406b80d6) (ReplayFast.packedGroup 6 0x44f43bd8765221e06dc31245478e6e1842274c63300f5135640c807289970d74274414f829e03ea231c3b519590f562758727017e178a1c9c69104aa1c9a1c8c35104aa1a6435282f90cd90d4638985fd05f2090a1a2c1cb048901ce039817683ef0dbc5ab880d02a20f52039c1f70b6a0244039429f9bea0e7a039c07b09aa07dc34886b903ee1acc03d8f5b00e6027435d4073a22e07dc1a882f700f63d6c1b186bf02964a843a985df0bea0a7c6b4901f00e61c9c8b681eb04aa1abc1a2879b07220e4c7018e0722090a7e35f87530cea4a842ef835105ee09fc03d839501de0a7c3db879f0d5e01cc39341f780f605dc2e084cb00e709c47ad83630c56118c0fb807289d702ec05e861289970d8c13c84cb09d64bbc2ed44cb89961cc2275cf5b09d61bd4389837d017618a40ba81671c621dfc2a3869889d709e406485f90c2602ec27545f984f202f4275c09102ea38c42758009024a0fd47a4824304aa1a922edcf5b0dce17f438e837b022a02ec2db817502ce38c43bf85470cd91706370837b01221a6c1c1862f0a3a37ec05e83230efe1ad43d384630fca1cb4392861d0a46158436686950d6e1b9439145af863216bc0ba433f86f6051c3e081e9229908fe19f823e882f105c31c8c84837b0e140de45af86c233522d2c1f9095e0264539456b8a1e235a29dc70503ae1c2200bc0171f4204dc7d6442b895e10ac04c8a6c81ef03cc07b8a908a1f1f540228f5c8843170421044eda0e241dc1f08ea28063463401840e9843e03a494044d38ad615dc33d8594895f026c04e811e86171824362426586160992250c39d151d122e09290f9097511367f181351d4510b62808672882f18e408a8b0c87ff0e7465843d386860e9e59d873b167d0dd6579873315e90d0e3a0873716790b5606092790a1d08ee1a184ec82b317e40ac8cc102e22a1c4d686b5015a34b4588823b0222443c3b687bb115232241da81291a3e12b4695423b82b2330411d84d917f908ee58885f902b233040b88a87015a34b427d852122ce18742778b930476079c695423b86ea02ec2fc8159198226b435a852122ce187411d82d519110dd60ac8cc1063f0d74257423b8bf205646608171150e02b469684fb0a42459c30e84ef172609cc11941598bf208ec68f815917fa0dd41d38d2b060e2c446d881ef0efa0c7c1a5834f0f7e14ec5c98d2d027232221d3c15917fa17e409483a71621056611d8d1f10d62a1c0a585f90712215c696834f0e6e149c69586b50252322458882fb1bae17741d2827d0222097486c8158847721ac54385f907a62ff496383891a56215c11d43d38bf22c441da83a7878a32221cbc4510242473c88d801508ea14fc1e04207869a081a11dc7371a5907c6290833b03da07c411d90ac865f0f4c93b85a510390b4635a89ac850b114422b810a84bf08940a2422f862e1c2a116c73b0e823442102c3ff1c25056633c815902e22dda0accbaf06ee0a743bf87570cf204a45b483c5169e4ae45ce861d017a266c5c34145822a105c12f822c823f05cc08f81450cce29120a2c4bf1475047e0b98a29148228fc89e877f0eae02f432b916b0c3a16ba089c32f175503b613c807b015a044c076826d158d044e13680ed015a044c3a4827304a245ac0b8861d0e8e295c60684710a3a0b42089c0ed04e609b40568b5281db03b4139826d0e2a1d248b585210c3a1ccc5a882030cce2d040508b49153e21542698b4481db1d24399827304f209b4128817101da13f406485e50e2a1c3c8b58383215a148425086b50226019c96f844d08a2028408f8abb14562b1428c814509f6080c55986cf045e1db408d87fd0f8e10b4245411f8a4217940ac8a4d14aa02f41018a47057e047c7aa415986b2179404c84fb02b2069c3b683270ef238d446e8c0b04062f4a076c26d0e92094438a873302e245ac13c8383215a044c2ec85e504e61284033852106b203b455d8abd14562b1404c86cf013e0c6433386870ee62ae433a867f0f3e13fc558835d050a0812076c26d0e921c54399817122d609e41c190ad022609cc250847d0a4203240768a4d18161b3c10186670eda2f4c1d380a081db45ac2ed85e500ce14841c180bd1f2214ac1cb92df068a03b41eb92c51ef629523a4c26d04f209cc5a7817114a602b46118c090d9e1d243b68bd90ef20ed4050913d15851d261368279181209cc0b880ad18462d3c52986cf0eda1de46fd8ac28e8f295c04c8b52897712ec09f813d1cbd12ee736813b1f45035625d80d48e8b2e4c12d8b468e871104330473f90e6368201fc03f03c11cf695d88a88e7318a417b85c48d470ed402645eb84b60b7a2bcc5730af21982253c70123ed044656884a7022205ca277c0bb06fa4b446fe8560894f1a8c08880ad18d2129c8b5861d135a297c62880bd0cba312c2778bc90c5a17ac3bd877f0eca1d5c62086cf13362d7462d835f100e16022f5c51d22e644f461786db18b5006e00d85ea8e6b006c458473180362dd2395c01b16991c9e00d8ac08e4b006c60f4723803635aa38ec01b1a4d1c6600d8d4c8e27006c5eb46f7803630b237ac01b190d1bae00d8c7c8dcf006c65246e18036329a36bc01b16491b4600d8d008d9b006c6af46cb80362c0235fc01b14691aee00d8b0e8d73006c57146b380362b3a356c01b166d1aae00d8cd88d53)) (q (ReplayFast.packedGroup 6 0x2a8c58183a305d1021e30387428063021c0d3803119ce2c1407f8576810f00c4582857702e2021c65d40ff810e32ec8b580ad0c3a34441ad865d19e500c65828cf30aee14841458cbb06ee384c3bc87cd00623444387873b1a1a0bac5fa817304b2051c2f8818480632c14679828b1976384c3bc87cd06ee15dc2728b8910f215a462180ff00610a2e2bb80ad19e62c141458dfb227a04641da80a085172c142bb8171034e02b468889ad0d6a0a2c62183830ef61d9436780751712023c14c85d304d2464c02442998aee05c40d380ad1a221dec3b28075011e1b3c5c48b05135a1ad41458c4306ba45ac2d182990562343214cc633054d0a3605d837d19c6059c050811505b50a2e887876d0ef21eec4548119076a341489e8cf284df0ffc5ef4223807e039a0fbc171053106160438c4317120e84686417990de00e201fc715051601cc280803f02f21f6c38f41798e2a0a2c039803f02f21bfc40e41798e2a0a2c0399289203205e411192a10ea6061421f865503ee1c2a111c33702e507de2d5912682f300fc38a828b00e6255420381730e2a0a2c2088072812702ec05e8bec807f1c5401f8073012616fc328818502f1024e38a803f00e6024c2ff85f504460c42049c03f254209bc2aa8660807f0a7432685ff051a4a240fb89350d12024c2039019007e05ca0fbc1f706de0d8c0b941f7853a180c944901924a6101c0b981f7245e3d8214ec75d254205ca146c5bf0c920614173426f8c964a8438a826f05ce01ca137c64b2542194c986817283c316946ee4179a61a05e208bc117034d062627481890c6605461c5815102e506263198139810e1cdc3a0807b1a1e04e40d3885707120e1c1518bf28273021c3a08377069a045e7158cf0810f0ddc6738087034e0d347158cf2810f062467385770716021c5fa852110360ed430e804d19e6146c08b83f305a9021e673857706ee148417585272406343467986d90c5a08b41318e35010e04e4257418983122fd42bb81e11a1a08b41c4885683c306245fa82eb0aed062608c83c50aed04865a2928917ed01be03184090a424af409481190a060614806806d03122c1c1e28bf680db4af43648899088e0a7432786230ca601b48e78705002a460c09081e100de4b2c0ca84b083130d3c281900d00c6102429092bd0252046417d812500120624325881d0d8209bc146834704ba0e921a3caf9156e19ac57d429d8d92226424e849b0c9e188c329911f202e115438280590afe07820c4c34f00c6148495e812902320bec1b98009065e062457c81ef17d506261a7870f019213dc14e8ab715f609641f98519017e0e3c7a78db703121f3214ec3a5053a146c128877f0b961d5c32d861d04b212145f6428d954607bc5a2423780c60546281900d088a039c1a3812902320bec0a892c70a2e002414683cb046d0a3617d860d046f43a487783a5046d05465fb873b17e5039e281900d029604a429090190ea64b3c9508689088a103420d84e7072a039c0a883d702420a321a3c32705d204a4151432782520bf608c83c516050ba639d8b06846f2c1c39d8b02834f069c540863b015a05ca0d3c1a714b20ba453c823714d618ec29089ad0d6a28b428d83230232080c2568a7e834f08dc53581a70706004c17e8a7e834f09441748a79046e29ac31d916b135a0e0c1cc8a2d0a36045c0d382fd14fe04a415f82ed02323d2c09f91fe85fb08dc5358733056229f2176d0b700250ba631d823714d6199c53f916b0c3a0ba43998a7c85d328b431d82eb00c62924539820714e90b6e1da811885870ed4151c3c5023109de380849a846f09dc11b863b05d629240948119078a28b213bc73b14f908de39b8a7e828f1e643c080c1028e0b0c3d786970231069e05e8a748233046463686eb034e02b464141a7823231b437581a702e2298a103c3f3009d069e08c8c6d0dd613ec0d38bcf040e2d8c56c89d309dd081e08c8c6d040e079c64041a7823231b41038c81034e4b745b141a7846e31fc27d86cf01321794130876d034e1de41938c791b162b6211bc2eb0dd5081e1ad86eb040e31dc244876d0ef21ccc63f823705d62f3a11bcad90f3231e2103c11918da1bac56c916b0c3a0a8c5b18237179e081c220828904ee181c63c80c90cc21e640ed877b10c2174211bc2370dd50a8e27d86eb09de2f3c11bc2eb040f1ccc63f41198232320c10387371901081e08c8c830546081c63b8ad918f21bac1758bcf081214841f9866b068e013c5b186c10c3a172c11b42a38dd60464641838b0e76018c4ca42078e7631fa08ccad906ee1bac1038c81203230a41a48119109e0a8c2048c7918ee0bb47158a6282330b6c5b18207190231fc08c8bcf03ea05b463b8a63013e31e208ccc7f05b62d8c56c811918f10b6e56c86eb040e3204272849f1c1231dc29085170d8e2f3c1a38c78840f1bac280838b0e8231fc3eb8b63069609741038a63231a0d0456c83a518f5081e37585010e8231fc3eb8b6305d62f3c0f5825d21a61b7c1038c770c820ba496082fc840f1bac280874118fe1f5c5b1809904ba0bac86985f3040e30a20dac461005d03ae1e082db077d01b6291806d036a03ac0904547a19a15f4087846707ee0f021a8c54702df1b7c14885c106a21c4c1c186130e4e0f5428e816f0646460430a45c1876a1854309872701da) (ReplayFast.packedGroup 6 0x4bc06492df05fe00b41cc8d431b0a033c60d40f5935a0d748f18693050e18c2043c02300de006c0d380f5160e443c56490d701de16ec57e8075011e0d6c244809915f22a8c13289ad010e03ec01891e30aca11043998b02810f26b48b585a307060d743498287057a0ae40e88399010e37fc40440fb89fa1a7c18a80fb21961c3415d81d3091503d6037801b034e03fc564917715fa03d424a8aa309ca38b457c40ff80de006c0d38353106203cc27c815315f2139404c8aa280df008c05680ff006201bc3b6877902721ccc0a3876d0ef204e407f80310e66059c011828d02a2045c5f6416780460ed408c91730a3a33c414682eb17d904e65838cf50a3a45cc89e8139023105463b68779227a02820a3c16d159103fe011806f0eda1de407f81691592008c3b6877901fe05a4583814702ce2a8c26c8ab702a205b61588b0282cf0c5413981911f35054600d81a706b61dcc3cf85e501324a920a3c69f02a103fe33380a080df1db43bc802301fe01bc0a38167014205a646e815e82cf01bc01180ff15fe128c57e876d0f7626b48b581290d6a046428a8ab706320cf20afc129023105462518afc828f02b4011406f81fe008c018806f015a0482037c0ff00de1ccc2568d02824312b468340ff8036069c3b887b50eda1de41da81190cce00c41cf80230cea19ec01c8b071bf633d2037c06f076a03fc38a80a100de008c256812082730ed46834121825200c207fc06f09661db43bc8023160e0bac67a879917ed01be3b687bb00460464037803f01fd01be037811904fe006c0d3835305221dc43da802300620be443f812103ee05e467f4121806201bc08c802305221dc43da876d0f76006c0d384fd02420e7c25686750072341c28f8f5d0a1e15ac082853f002904867ad84410aca2c1c4cf8d0680df01bc08c80230eda1de40318ce11bf62be2037c01b034e04643b887b5073e1c5c03740ff935a0bac33386b5014222a428a8ab680df008c3b987ed0eda1eec4d686b51152006c0d38afb00d3026c954402382ea006e011817100f6008c13c8361003649a408c401b8d96006c2ae80bb06fa01a409c80308037006c3658069006201bc08c83f5064a1b42037c557004501a6090802300de006c1b080ff1c3616541aa870f0d9609e42d780690ab903fe03d806f82e2008e03786a90a42008c397806f15d601bc01186a9215a1ad4090814b028e03fc0a88b6e81ff01bc35482eb197232c428e80ff197a09843998031258e04a4004811906461da42518c33011e356c659415186d60a4c3378149900e0d9a0a3c06f196202f428e80230d5242b42d1861d01fe1484090850d02962f7c1be828d0efe1e9c3ab856116de0dac0559317201a110421d920903e20fc4213821d08d206fa090c14700de0524657812117be32c41f9852100461cbc3478aea824305240a3806f02420bac65c414982e2051e03786a9028e15741b0807b0b16052c0a48151049615620a8c09100de1aa41c083cd0bd2027427b871509a61f7c42587ed253e163a0a4c06f0d52051c076836102a1051e03786a900f609e403786a906c201ec2c581470ab205240a8d26900e50526335858e828f01bc35486cb0176006c1be8361086a1654387835500d200c409c811900de49a43544139803601bc08a83f502ce1b443be852300461efc39e40698176006c1be806f0d524b3408c827f022a0bdc0b382250efa1efc166819b0632172c0348f628243048427440ff80de03fa090c06f02e232bc575826f00de05c46578aeb2572187465880bd0a3a49fc3fc878322e644f40af40ff8046215a037c06f0e8200c43198151248901be07f806f00620484925813917e620340a3413980de00c439b9245249604e46878857070e0bf209cc38b248a01bc9258121006220341838b07058605b4026412182422c0c037803110d6069c090830715f2138c07f8ab704b2491494492a11546177c1a581eb013a0524129412180de00c41c5924510d6069c18380ff06ee04e40b4804d0e6e36c43bc87cd0ad204840b6cdb10efe1e9c922852106ee096405d83c503de0464190901d103505a60b48030827301bc09c815882d303fc92283410586051a0afc6a3023101be925924501fe057c5f9823700dd057e9228237248a0c9c037d2450812140c09485210a5a01bc03690f8828f1cdc5fb411785d633c207fc117248a0bac07f81f921de051c1bb834b071605a4026815f023210dc46e415fa48a04a40af4169822e4b1c0afc7370061045e0af8117071249149258857046e08b20afd24505d60e241c58d0f10ae05ca08bc389248a0bac0a3837701fe0d2c0af816902b2343c42b811682d3051c0c4815f248a0bac07f81f921de0e240a3837719d2215c0f08e3519c1057e92282eb02be13dc39d815882bf4914175814701fe1cec0ac809d0bd2081467841478712491417580ff16062bec3a0873b00622c1c0fa885715f2027c0d340ffa48a051c175838901fd051e0b6924507161484175838907461cbc396861d0d6a051c6878cf10e6e02f4709851d00621dfc96381290d821d5c026811924fe17740ac81690221051e1c492450a421cb40b683a30716098c39d822d028e4b1c09486c1009a04640af8169188905b61bb924505d62e1c8778b7f0e821cec71a8031171607d40b681e0828f062467440ffa48a)))) (q (q (q (ReplayFast.packedGroup 6 0x48e47ff411b8b1a0b2c37186650d7a20f4927802a81af104c3f240bb8176035c4b5875f0982208206ac3150511005e36b811b15de005c0ab8aa906be05c451881f1165613ec0a68b2710322b7c1588acb01aa0a7a0a6c1f1029a2caa0abc1f11656055c12a822102362bbc36b81711462051c199913e83e3046c57780ad0dad055e08d8aef0dae055c0568b2a82af2af436b814d05d62c9a0a6c0170e662ca200bc11b15de1b5c18c8171135a079c55482bf029a2af407682eb09b22c9c0848261002d053608d8aef0dae05c451880ad1656079c554852104062b7c8b5861d044209541bc83331b85046e0ff8b29029a2c9c36b811b161602d4591844105d62c5c0ab80c9066603a47c5411b83fe2ca40a68b27007e2cac36b811b155202742f482eb02522af456f82fb0951046e0a68b2704ea053459381ff16521b5c1758129005a2af4064833315be0494591825902363d220a6c63303e607c40ff8b290dae0534272927515962aa41808517157a0ccc26f8b1683e3051c13181ff16522c2c0f8814d15960d2498a8a3103fe2ca411186d683ff07fc3a08b2683ff08143e9876303fd081636b82eb157a0c1c129873715524a2459541ff8dae0bac55e8259162e051c6b8410fa20611dc2d1810e83f7063c0a28ccc83ef0ed45b541f58c1215fc38d41f3964e07c639d8b2a83df0c746c540638a3e018c94041e1a0a605a482d41cd82f2413a0ddd02302d24082009c3eb0025069e1f48012832312d4009418f897e004a0c4c4ab002506161f2801282f30f8c009416f87c2004a0b6c3df002505a61ee801282cf0fbc00940db8a3a036a046c2670119057e1bd820e82b713dc1094157805a0cba0aac64905c9054e2b9918e829b406404840fb86f20892046c3890119039e2b9846c80ef003c1d9406d809a4c24050406389fa147c42284511eba16a423a91310006151a01ec04d015a0282016c6c90cce00f40168155258e4b1419d80fb00da018c16c847d1be2004c07386b10e121c1429d8e1703b62fbc0cc814d00ee45e20a6c0c9005201dc727406d829a00b429180fb0a0614b4094880f00d90536016852301f6140c31040fb8cce05ca052c43d098e10e201ec03d012101fe07d844c807b148c364812900fe00f40a6852c807b1b2403f844702aa4b141988339258e148c22284ff1be2468418b822f0b861c2470b80590d3e406c2ec8427014a00f4907407fa58a0cc419c8447258e055433386c902a60c5c11782b51c2e01fc0e981990949054e18b822f039a0ad20a2c4b70025008e03d8cdb02a605146b68157153213ec66d870f0046044403d834f05f604541bd83890a4e352435a851d22e61dec3be87790eca1efc3e68d53059e0e3c047827d04a20f9c6ff90d882af336c0a28d6d00f60d3c17d811506f6055c61085271a921ad428e91730efa1de43df87cd059e0e3c13e85b107cd055e1e2807a8047008c0ad8c20828b05141b4815719b5051666d811102b63084108814482b701ec29386b5084a35220abc07b10e2054e1e28c2081c304440708b7682a3013495980a0829f1b0c0ad414780ee004a09cc99b002504be0978137097504be25d8131026a398a090c13509b63f9a07dc13f01f5045e08b8131027639ca08cc4ed0025045e7d281351ccd03fe1b8801281f704dc73940f588160ec2074c3c90025033e1c28247049207cc37d823e812705bc392408b8b32022c77d81fd1e65022e0fd81ff2025021e37382f70d3901be106801280630ebc009402d8cce05da011c27f06ee0c041a4825e8037155c0ba40138026006c0b94013804602b4009808700de008c00d81a7012600c40678353221e20c40ab80f3060a131427c8cff02a633a404782ab17160d7c07a8bf7070209a40f68049005a08540c3820904fa0a6c3d8833f02320484045851f225e03a207ac06f0036069c067910f106213e467484c10986024c0188087004602ec66b84ad0efe341c3ab851f0b12343c91d8cf4819f004c00d81a700de31148e98c3b012600c401180630e663102049c01300de006c0d38093188a01d4067801303ce2d52067c01b0132069a049c02302be006c0d3806f10621304043802305a20c8a009c023015a021c04980f50036069c03780cf0b760e0c367801304e62e0207ac01b034e01bc06790d701de0d7401180f502320a0c18486e9135903d61bd80310036069c03780cf21ae03bc1ae80230b76045417f89ad0d6a03d48b9877d0f7e0b3c13e83130dd103d628e8cea819f33fc2518d070cce12e4018409386ba033c14183090466024c34f870d039a0ada049c0f5019e45dc119806f0036069c04980fb0995024e01880cf22ee03d4119806f0036069c04980fb81de0aac07d4093819e06ec349835d06120a0c0ce80870466024c01140fb84e62e2a07ac0cf04660c24141835d00de006c0d390d7029e03bc01881bb099606743498023010e024e8b58367039a42dc0498c1a819f006c0d3806f019e03bc86b8119010e008c8bb8115070645ac09c877f1c5a1d8c67480f5024a341c2568031062a004c176833d04a211c406e813f1e9503d68bb89ad22d6168c29084fd0cce11443698063023a016468790fb19ea063c1b392df017a019c064863f1b99033e08c802309fa14844d6916b01f600c407a8f5d0aca114436980370d4e11d4093812b119a) (ReplayFast.packedGroup 6 0x814028806701a2034c7468ec51c92015403d852b0dda3bf4921803b08fe486c73a81930049014600781db0aea15bc2b885c70b92080403d91550c8601447418d1b024101460078643040a07840e381db0ae2156c2b181fd0f0a1e2406587b900a214c42f785350e221c5c747420580da48c400781db0ade15c42e385c90402396c72e807b22aa190c89681208403004c0f041938596064a0f0c06d2462003c0ed85730ade15c42e385c900f607fc0f080d31f0d07862e3800f00da48c42e4807b0ae215bc2b981db03fe455406981e11f1101b62e3807b00da003c0ed85730ade15c42e385c922aa07fc0c2908f03c2422a0ffd1551d623ab40f0c6430e2e04863768d6c80db004c00781db0aea15bc2b8855b02d239f475c8eb70066158c3c687dd08ba0edc028c3fd0b8e1114018c57503b615cc0bd80e3001e071c2b785710b8e156c090806d03c23af4028845d0f1a1f741db803100f50786009812183c2424c754902f00a207f43c280cb11b6425484f8f830e22165c0a2909907b604820f0c1e11d52061484341e1802605a4759416f8402424a007c57503ae076c0074117a43649da089c0cf11c501b60098ec080630ff40e381d703b615d42b785c70b921114071803103f213cc1e18785019610b40368117022637c4471819706be0d9418d41178a7a44c4921800d2432045a036c57300d9044e0898eb31d16210475f411382de078446d9034806315d41fe844501c615cc2b785710a7a08148aa840107fa1114018820903fe02cc08981fd041f3a5c0b790588227140c1fe8445097a044c3ea815101d208360a38eb2841339fc8988cf90ba108168338ebd040239fc0698f908407004c72d4201a14605bc75e41ff9c8a05bc79741f5903a149c6f8416388da11a429e8163001a44c20f9cd4b0e76332a0f8c4510a3e15ac3ea853d02c600348988499092e1b6c88d41938a6e165c0c9883c83c305bc85241cd8c120ee40fa86a1115a160a0dec73b177d06ce0d98d3e8363429c760816f212d069684681851d5d068e0d1817902ce3ada0d1cec3030a42a20c5c18b1d5a069c761418b8026059c84d418183023adc0b48eac8303004c0c2908a82f7038c3d480331d51058e29f83b907f5054e2648180829b09e403d413b860a021a086c35f259903ee0c281691d2503d60f081a70399033e1989220818b0c340d580ce818309442d38174815f1c3c31485c50e72026e13f835501f5024e14a8fc88117223c0f68344810b332c05e8af480c7018c7c081a71f19018e0b481791f09017602e8f3102d23caa02ec179034e3c9a01dc0850135009e1a885fc803308445f4825b19b500462fe80930485003e0138efd004e018c02e818f0076490c04580110182167c898800323f63a4c2b68033223e3a149218e6b1d32003c918817b015e031474f80191d3a1c0c157810d2542186a062ce851c9e1c0487d864f1d36092411885fd182211040188bfe815f03042cf9131000647ec749856d0066447c74292431cd63a646c1817b0a7e15c474e845d018a00640578e9e8033117416585970cca16e441b910d106600642f083b6818b3a6474984f31c8210041008b8d175211e427082768183167c898800323f6490c06240af8b3e44c4001800d0136486c20c8163015d026e20783fa8117009c88f924300c648c402e818f08a2026c00980c10362211407a92631fae3d94810905708e60b2c381808a81eb211410c81a301ea19b438185850d2a04d48bd40f58076080409a8fda8183063c013805d00c6026c921870109220314931889f094e08642c480c10e7e19b2062c013026a3f5a04dd11f248648c46c1809b0e02124406080c52462360c2cf9131001a447c07a921b09fa110a07ace4f0f9609242a540c58e0211447cc83b10ae219a41fb842121f5030607a889e81373a147358e4f1d3e2114165808b0e0616148bc807b00e616d4327824f08e1022e2db86ad0dce03040de85fc80c7009c921842e80bb009c2cf805d00da1f84031406d9d2e004c82840639cfe174202ecefd0b3e15bc32a802d0b99009e0c7814d004e06140b48e9324c6390402e86550d16380420a8063089e175c3078e9f0906112c10f8d2101362a52031c18502d23a4c0a6868b0caa1c0474f848300f6087c036405d804e06140a681691d26498c720818f00763a6410c805d0e021c0c74f81f11d3901760c281691d26498c72082010ae6233474d859100c643ec5dd85cd1d3e16842418e85031601743c280cb23120f3c0d24063919a3a6c336857308820f045cf8005000610cc0628e4e804f05340c7803b02f6382c74a8013209e15cc9318f1502761c042ce85d721f623340e3821920ba022c82f818b2046159c33685cf0f0a164c013844105920b0422c80e70782198c36e84fd000614841cb80628277004c827818f02a63804022813b1f5d054e8318013209e498c78a803b0432417404581530e0641840f8c6650e2e159c0c5878b106a05143404153919a2074336414d9d2e061482c403b807639ec0a681351f9d05360a69005007639ec0c292432001053601d81671cf500ee0a6900102f240140ed8189029a40040bc900501c605a47ff803b147a054c86e85051ffa07c4804840b1bde05441d88493026e3f3a0f8c6b5090605448c1849c82af147c1d8414da02e01942cf9005034e)) (q (ReplayFast.packedGroup 6 0x192c3278279008200040c790ba80830d7c0ca8040809f013c0134015804e45ac31182790882144402784fd135a45ac29084510b020054171810f07f607c400286a70209013e0c4803c804f05dc0ba8055004e02dc039402788860154303802704a205d41b0922b0a26074432d861d1b9e07a440684eb0122011c027801106fe025a027c5090296024402783f10111025e12180110e2600b40af80a0804f05d40bb80470a12052c013827906c213ac22180c91eca386c205808985c601860c480a0804f05d402a8e31004e01cc39283b50d9a146c0188259016e1aaa013c0551c62011c28483ad00c2110c303888902ee02ac23c842722ce0fc430e804f03ce009a027c04f016e02ba030c0551c620eb402384eb08860324303888902ee02ac23c814d05120e0c10c8f6d0e5a1c5c7b886ff0afe46d202ac4eb00aa1c540ba808900c2024404b80270c26491428e81470c2247fc13c84d70e25025e1ac81eb028e00c406e80910a3a0a3c3af85c5076a054c31440898e2a1c3c1288097018202440db808180220e4412a86a501361a62030c72b225200c202ac04700e6060c1da86950e4a0a3c12a8030804f1c94013824280a3487c434404b818205da023c047028a062438c4047805a0cb2019c40b008a11a48fd4031828e0b7a014d07500263a92007c5750062038c00785730ade15c42e385c90ab601ec8aa80290386072488f8061036205bc3c487b90e2e00cc32181fd1ada17b45de86ef0b9e13cc26e80cd210100ce1079050805317242e3800f006215bc2b8857501c615cc29e852100a2015401481d9202e00cc3c280cb009637c439780c9008e08ac0cc87e320b100a6018800f0052490c03f40298b8e14842b7857122aa00c400785750ae6172429e8061036205bc3c287170196012c6f8881b0e5e03240148d7f035e3dda02ad02b207640bc02a903e806700cc838909320a2425c32181fd071a0a5c070403380660f0c266921d20d607f4858406181c605ec0d8921d0231012e11091550fc6012c83b90a3214e1c5c3778d6d0c8641640ec820c809708848aa90171cfe3bf4898924305661f5400680030096099c20f852d016206842818d75058a1be47f381a91de2044c1564047866249c201dc18f0a9500c600785750ae615bc2b885c70b92156c018803b00c2011c0a38e891d1e3a1c74680551cf1011e22283fd0892070c88f8047019e413c75380d31f0101862e384490ade15c48aa8031001e15d42b985c90a7a07640e490170376018481390312066190c37c901480c305a4030403b8a7a39fc01885c7001e15cc2b785710b920204222844909fe00ec8aa80890172033e0c28e89038607fc07d4089a0de423c816908b0df23d040e181c90e2e069482786371ad9020629e8e7f0062171c22283fd001e15d42b9856f0ae2156c0b48047039201868148ff9207240dc02ac7170a65011e009806102d2117473e8f751d4100ee0448081084d00c62e38449033601442b78571088a13fc00785730b92015401880470076033a090c033076d00ee2249155076a071c01d40478062171c29e800f0336172402a844903ea01442b7857122aa15cc2a082c10dba1f5401d8d7b0322011a042c0290e6e0b5a023c017017a331469a873b1a7100ee22487d522aa048401d8f7308ba3df201dc085007602f41d3403b9a961cec6a44031806201542e38449033601442b7857122aa15cc2e4853f008e3bf492183b50075071e6bd81c706862b5a0e3c0bd192a1ccc648403b88921f5422284ff0df204840c982c503520b1c6f488df1fda00ec90d41a988ba004c73b4193995a31d439d8ca882433334089cd590e76355a023c5c7001e066c2e4803108920144023856f0ae2111427f85750ae604846bf872d02260184379853d0a821b743ea814503f60bec64c406180c23ac40b48eb88243171c0cd85c9089201442b7844509fe06bc089c3b5019f06240a84061830a004c847403180aa171c224819b00a215bc2b89155006215cc2e4853d03b2405c03680610a961d54399802880c315cc00785c903b204840cd85750ae20e2406782451bb605cc0d7811300c244ea090d04502d2411a089d22f243e3d82036cf6502d23d9a02ac5c70892066c023856f088a13fc00785750ae606a43978df1047a09040ee91f300a9014600785750b8e45ac6f8826d19aa01b40ee40318336171c224800f0aea09440ee803100a20e0c8b5839b1be201b634180ce80a3171c2b78571001e15d412881dd0ae61724089806d1af601446f841138892111427f80b980be0152036c2511af6092400c4055a34e44cc21340318336172405c80310a960146128800f0ade171c2e48113019e33541f34031833600c402880b9001e09442e384490ade15c48aa80551be2044c0678cd50c862ef439b8b7680ab089c05c8251033615d42b782490c862d3c6118f790e6e2f9a028c0b9001e09442e384490ade15c42e4826104ba01b4067868d00a100c629e819b001e15d412881dd202e171c22283fd089215cc2b785710ab600c42e3806d04ba0984128805480db09843aa40558ade15c48aa80b9001e171c2e480cf00a3335466e8cc9017a0dd2018c227006242740b490aa806300c48459075201e1f8c14b8812806305a422e901320f60a5c297400f8ade15c42e3853f03b6071c007803100da) (ReplayFast.packedGroup 6 0xbe75e8067005e009424881170b5249dc0b19131000603aa08bc0870816045a017cebd00ce199401780870816447c746819508fe02d4273848f023639d20cac15123e2121c73a402f8de2019c1548e810846116c0178e69020202d40b1c1630b5905d60ba9064804f009c66582ff18dd06463998b148307166c039417d82fa3f120bad05902da4142054c175015105f67df816d1f7505de0c4804d016a452c04d4127816a02c401b4035814e049c01a417582ea05a48394175878e05b40bb40a982ea41e2049c0a9012505d60d3906e82e305c40ba909082f705ec0b481a71f8105ee7de81791f7105de0bc906e82eb05a4850417182f2069c843416f80d21fa43f887790eee07ba0b2c3d306ea2bda0b0c0b500e602bc152415788a2055a0afc073015e0bca027c0b508cd0046027801082af440c008415382ae00420a6d28d002100f601e801081d703ac00841498ad6004209dc5bd002104ce1e280108253219400841278a2e004208cc81d0021044e3238010821f21c4008410b85d60042082c129002103ee4d6801081df087c00840e18faa0042000c001002100e601c801081b3162400840d78eba0042067d289002102b60568010819b45ac00840b58a3e0042058c4fd0021029e290801081471104008409b8a5a0042048c52b0021023629480108117140c00840898a020042043c4ff002102062b28010806b0e2401a406ba15a0042021c01105d6004402181ab06d6052c14981b900d63d8495c80110a420582035c01100d6052c1b58293071214844388043035a099c0d581ed08de4714051855322b501ae008814b06d60a4c29080430356023498b91c522b5010e040807b00860c6c0588091001e01ac097804b024901ae008808106d6052c0534043819a01ac058808100f60dac021882304ce0044040836b00f60224058806b019a140c28f852d0086473c0458249010e4c5c9788090810f01ec1b59225050a43cc04385528087004428f81ed029e04bc91280b504ce085420190f30492010c2a2809a816b05f40978043012248c404d408b84d602d44119323025e022c04d40b5802209ac05a81ed111e092410b92f104710336040812500d602c41b5814b025e0044053c527238a0a4a035c0110162099c0359317014e03342678516819b172c222406b80d6029e405801080d701ec0408267014e02c41b581ed244a085487983ed03a201bc0458445010e0a14035408b802214a4912808b00d6208c45c8285093503067de81311fd102c613380a703da47e41c482448137004428f80b1025e4a04085409184ce0792040c081011300441b58870810f0044281814b081a0a02040c14b03da0e141b59149032e0524975407b82e20042039c00f0b9901561ad870f05ee09fc02a910e80970e242a1401b8b8e1802008c17501360334008809100f605dc13c80730e2a006c35986b90d5a19ec31587e5255e104c39a8125028e39dc3418088803701ec00a817502ee01ec13c80110c56197c9578361028e1cc4092922b03b639ca008c01b010e1c5438780810e4e012c008809100f605dc13c869101920f5435686b303d60d646df867b1ee2030435c837904fe42cc30e80d681831ab403d817704f202443598305061a3d8a043c0870b69020603d817704f2135c0408091003605dc35982f700f6012c13c80c907aa0c647b1408180361ae2025c01b00220e4a00dc011012205dc00d80730e1e1c54060808100960302066c07b065205da060c0c900f605dc13c801509d63da204dc07b0aae05da043c177018205d2008c011003701ec00d8176808f13c4824401180f600440bb827906be4bba008c17702660d7c03d8279049648ac023801102ea032435c8513015600540e785d0802301ec03981770266092c023862906be09e491586f508861c540bb8091002202fc03d82790192026c0a382071cae0714114404780f601cc38a8177012204cc1258011008e021c1af8379019a04542758175010a051c284877f0fee1d8c0778165011e0362066c07b00e61c540bb80910266092c008835f04f248ac043870f0d660d54066814702ea03241ea93170a26373c0778187039e07a46bb850a819b05dc03d80730266092c1af82792456026e221809102ee1acc38a807b04f203241ea86ad028e19ec7ca8e570136076c33482568197051c06f40878276021c17f86f6818b05c40a640c186c21c540b884d500f502e60a382d2816f483403a40b188ae16ca057c00f21f5026e6c085250cc1013e390804f0616111204bcd33245d00d60078034811349ac1248335038a36ba042c37b12c9015619f876c802b0054175805500e61c54192806080ab0054175862b02ee09c40624041810a152a013c2fb060e324a00ac0150012009c00a804102e200b41da834100aa31bc64a8737192501560c78c0b078a332a020c015001202f40a3851d004e00540b88503005a0ed41a0805501121e64018877f04a209543b180d9011e063c0168027002a05c4290844119862de41038041220102260c78be880ab02f40a3851d06ee384c169877f04b209743b180d9011e015417d811524de063c077914516a101565ed873717b900260c48008802b00540b9404f8a0219da020c52106620cec0e584030bee192c0938728802b009c00a916b0c4602b4027802d0b020ac430d844122d6))) (q (q (ReplayFast.packedGroup 6 0x3e022800f0732003c0228033003e09cc0228035001e0944024806701d900ce02280090066003c0ec807f057e03ea019c00f008a00241cc803320fa04f409f81371f8a3aec91a8ff08067011400780090732013c0ac863f00d641fc09e813f026e3f1c75e9235006501ae027806b008a003c1cc870d252a0332035c00f008a09cc022800f006a013c0ac80c50012185c059804901323cdc31f8f3880cf02641ab8147017500d6022800f018a013c0ac8a890e662a2a00fc04f02b20644589400f801e019c022804f02b2002407d807b0706119401a806b06be4b0c1cd81cf062611ac6d280810c3e042400f406b801e013c0ac80090c2e012413090650c7e419a024c04f02b22e5c3998b94806b029c016813b0091003e0338045009e00240e981c900f6119401a861708be2e5c07d80411092003c15f86fd005a105c8bd403586be020a007c15904c2003c020803503ce1d12033c04f02b200240a38e9700ce190c31e8ebd02aa3afa033ce970c8a3aea032c279062601e413c835d07360ce4408819d03a618643e1404f808a09e400480cd00f6189c0279017213e0f644d185d0809f00540858065007a03a40648f8b017a013a032c2b100f6033413c857b010215e400781090c3e05f2028cf8f1f0605b47c5404990da05c417784f5045e050c3824045801205da020c0af0306046200ac18f002900fe0008176802b005401dc03f005300b40304015802a332c014803180f62a3a014c031005200ec020877b01e61d94629848922ee34546a586cf00ea1e445cf404180620054665803b0ef61d9424490d71a2a3d6c6a5403b800200a40408d3f163e20e4085854a805300c469b91f50eda1de40148b1f192606cc04280b5257a152a018c01519960d6c1ab8d4b173e02243c34015963e042c60580151a6e00a40998c9280530ed42518d3e802b042c6058001010234fc28d8259006100260008444800700b402640018216028c06480010116005401d8041008a1c1c1b5800300a20194024802900e20022024c03b002a011402440038076005402280410146051c000814b0192000c024c18f00cd000e2e58e5902f2069c72a80031ca5011603d80008083000403d80490076005438380cf008100ee000807b002a00ec0c7804915e900ee01d8045002a051c06e875f0ec61fcc3e98049031e01ac57382fb2256024c557834f019e2cfa035c0a7076a206c01e861d027101260168048808b028c0008147002a2bb455d8b09008a00ee0c4807d005a00ea024c1890079011606e87630fa6011455380cf16420d3c39b8093163e041456e404586961a140498b2101ca2b72014c5cb00c500060b98015008a0244046817304f20004051835f0312051401d807d00520354086845104760a840ab807722360122022c0450199000603580c9002a0002038c12710d901ae05181470192268c232806b1caa01c493181791cb101c60518465028e03244d1807100d735e40518003226a394c0d38e588003028c000809b0ca6192c10c82a90396193c053806b02e60d7c10d80910476018c24692768003028c2188001013703340b9401382c2004a04ac10b0191024e1b9819e80e728dc3678aae80e3394c0b48e5480cf2bd412c8ac480b33fbc0d38fe4809f2c2405f8ab8809302d42a84045814610c40004037815a05ca006c1d500ca0032019cff10c7e3fca017c0931fb100ae032901100e2077a00fcfc50c8a3ec2009c0ff002601bc88f8157003e038422880b1016a139c1fb83f9081a00bc03b830307a201ec33481071b4e0ed4015402f82ae05fc037913101c219c406b817280570c6c0f1401f81c21a4c22880b122c203f408e8103016a028c01b816100de007c27380138056059c0098e20805736340d38d86803f0fdc1fc805907a2007a014c20b0665009613480490bbe0e046c885d2801b214432f4005801a3adc0c081a30052001436f87030e023b14012802b0cca06fc8fd8e81008a06d47344005801a060401780a3010e00a40d192631c923adc05781d7004a00ac74c848323f6054400280d102be1bec72d402f805200340d1818124c6392486281d71d3203449918e5a805702c401280ef09060542014cea5001a068c0c08067027a39a4046803301cd003601583ad03163bf42cf8e7f248600ac1d68203005e024400680290cb2004c72480d11d3100a6039844501a6109a006c02b226a003492180131cea00a490c81311cd100a6015859f1dfa00bc0488013248639d488f83ad00ce0ff4051840f00e6486c012804f03a200a2027ce8d0596165c1d68e810ada013c76285b908ba20dc8868120809f1c0c014c137005100be0098ebc8057026c017809501d6013c88f9041010e019c857840b022e009401591f102a2121c7fa402b8b2e019c05a84e7091e3fd4165802b0f2a201409685b91f96406c85a404f81d6013c04d40eb805e426c9218feb026a0252069c0b5029e0fdc2e48058813700bc04a80670006426c2cf8e7f1f0e424c222865901a64152001c101016a058c0758005000644c445b853d077a119c0a44095805e3ab476185730b3e013c04a83c0809f021c2b980671dfa44d405a8003245a054c205809a805f019c0a38ead1d7a00bc762901b1cd2013c043840b022e00940ca80b509ce123c0988e74809f15f407883c1000a000c08088b7009d) (ReplayFast.packedGroup 5 0x454006873b0266352c61280db00ca099c0478066801b332c06d839d011e00345f4401180e201dc011826300d6006466f80430186023c015400b8a3a02e2004c0ad009a00240298023076a0172004c00b004e00441b685fb0c16006c087830f00be152c0878e17019205340048039006d00260048050804f0ed4005808900d6009c950836f00c6016c0878061023200a42a580c9007612340e0806c804f01ac02280270a7238d468a8b9f1996324c547847b0c82302c17a810f06d2314a013cb1f16262abc04f8a36801713941da806b028e002c57a8aaf00662b9c89587d30ec6037406f854b0132043c1b78a368017051c1da84e500d614e47118b9f1996009c649912b022a04cc3e88c0b0ed6043c025800b02820dbc01680f718a5007e048860509022e9400f40698912496403440498ec6032a000c001009101de000816480eb00040c1404180020102038c001032501be00092fa8033000400c40238002008a035c00107cd019e000855280cb00041954063800210a2030c0a702d5017e00088a280b7000402d405d800232a202cc0011ad9015e0008d5680a7000459d40478002044201fc001177500f60008a988077000413d4035999614742f58be901560032017c00718ae1364608402b8002332c66d8af502b64adc6fd4029814e114405882dd02e6139c1b792a10baa0b8200dc0a706da114404480f90a0e15240c689e48027000422881270025003606180428003029c06c803f00f600342328001028e006c01a81131d65006e01f807b001a02cc02c801b0bcd003602c80010052020401a80950ba2003482c8f2f01a23e2a006c059000200340154029812a00fc02c805300ae01ec00085d1012e019401780290abe05d401e80d100a100be01d80570c3600fc03d800100b2174404b814503a6076c0718047005e1be462b405984f200fa02bc0a7000204a2006c1db001900be0c3802e80a7000433e40398116015a00dc001003500b605881cc8053000432f4015802a3522008c0890755001e18c802d000e4c2403040078052001c01c86fd08a6029c01c868902520d8c0448010800f1c2c3868105005a049493b80072036014c097404f84c208d2024c54d14e1007e0248179003d01266c681851c51007e0b38d88800f007c128806f0092062402680a106c649a4003817b026201640bc81690181012600f804900de48bc02f806302ba034402e404980de48bc03b8173063e007e00f806f01ea07540548049027a05ea024c06f245e01ec03b8d3322ee0182022c42b0e8242ea01ec0451e5d00d601a803c808b3cdc0b68f28806b03a400a4033860e0bc200fc1890099)) (q (ReplayFast.packedGroup 4 0x20c48fa80fb019a010430e8ad3002e0294012808108a20f1c037801e801700140068011017a147400581f706f602e2005c005002201ec0058013153a013c1bd8462802701ec28e80bd21ca295407d83b50d6a29a419184d914c100460058d4b181601ec07d83b5151e1ad464984fb06f6045436a84d918a5002e00680050752002c5cf8d4b21ca00c2005c37d0752002a006c00d044203241d4800504e601ec00885df002618341264013801e161c25040119eda18d431f8f6f00ea3daa006c01104e60034008837b000a02f4005401186be00442ef80fb019a0ed43698bdb11c604aa002c64304b6098400281f7002600461af807b01f603341da86d314d2324c5ed812b02de0042002c25b04c2190c0028aaf00272b141af84d900f62b4c51b8b3f163e0d5402580690023201c007400584b60944002800d9a96302c1c084d900f6314c02a8a8e800b0b0431e825b0c8637ec05e851d0ef61dfc3b2875724fe10ec03d800f07e2130c0438147001a20c40a2802f0102049c00984150009003612886430042098412d8a55023e0e0426c835f03da0eea000c00901420ed40388123000201dc29c802303e637ec05e851d0efe1d8c00681470172007401a806a801b01dc038802303e60454007801101b6027400681bd16f100361b5800f0046) (q (ReplayFast.packedGroup 2 0x5428e8dfb0a9e10743bd8057008e1d9409380410d9e134401f400580162c7c005807b000a00340fc8b3f146e01cc04c80490ee50036005807b146e2cfc1da800d0016001405f8ac5155e09a40f6804b06be100c0478147016d00361ad84fb001600140638405001e023c557814701ba1d7c3b087f30eca) (ReplayFast.packedGroup 1 0x31e062400080070005000600480a100020014029800500f60ed402e8059007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30153 : (runProg 6 (evenMask 217) (s30153,get4 s30153 0) p30153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h44 h64 h72 h76 h79 h80 h84 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30153 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7503,(R u1 Z18 1)⟩,⟨Z1114,Z4683,Z1114,Z1114⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2773,Z6434,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4179,(R Z7708 u40 40),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z5155 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2191 44),(R Z5669 u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2967,Z6801,Z2967,Z2967⟩⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨(R u12 Z1425 12),(R (R Z5272 u79 79) u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),(R Z5774 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,Z6954,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4535,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5466 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z5978,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7128,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7568,Z35⟩,⟨Z1148,Z4714,Z1148,Z1148⟩,⟨Z1972,Z5581,Z1972,Z1972⟩,⟨(R Z2809 u63 63),Z6546,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z272,(R Z4218 u79 79),(R Z7770 u40 40),Z272⟩,⟨Z1335,(R Z5211 u79 79),Z1335,Z1335⟩,⟨(R u44 Z2243 44),Z5696,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2989,Z6830,Z2989,Z2989⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4410,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5804,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R (R Z3208 u125 125) u128 128),Z6983,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4566 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6054,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z7176,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7618,(R u65 Z68 65)⟩,⟨Z1190,Z5096,Z1190,Z1190⟩,⟨Z2070,(R Z5613 u100 100),Z2070,Z2070⟩,⟨Z2853,Z6719,Z2853,Z2853⟩⟩,⟨⟨Z320,(R Z4243 u79 79),Z320,Z320⟩,⟨Z1360,(R Z5230 u79 79),Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z5721,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3026 127),(R Z6860 u40 40),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4462,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5419,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z5826 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3282 64),Z7029,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4606,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1761 u100 100),Z5510,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2661 84),Z6122,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3589,Z7259,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,Z7657,(R u65 Z116 65)⟩,⟨(R u8 Z1217 8),Z5124,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2152 44),Z5643,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2892 u128 128),Z6752,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z429,Z4342,Z429,Z429⟩,⟨Z1402,(R Z5252 u79 79),Z1402,Z1402⟩,⟨(R u109 Z2322 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3053 64),Z6908,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4506,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),Z5857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,Z7103,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4642 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨Z2742,Z6238,Z2742,Z2742⟩,⟨Z3642,Z7343,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7510,(R u65 Z22 65)⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨Z1949,(R Z5562 u103 103),Z1949,Z1949⟩,⟨Z2777,Z6454,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R Z4196 u79 79),Z7735,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5162,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z5676,Z2209,Z2209⟩,⟨Z2973,Z6808,Z2973,Z2973⟩⟩,⟨⟨(R Z508 u76 76),Z4388,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,(R (R Z5277 u79 79) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2362 109),(R Z5780 u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6961,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4542,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5470 u100 100),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2577 49),Z5994,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z7134,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7579,(R u1 Z39 1)⟩,⟨Z1155,(R Z5058 u79 79),Z1155,Z1155⟩,⟨Z1976,(R Z5588 u100 100),Z1976,Z1976⟩,⟨Z2820,Z6578,Z2820,Z2820⟩⟩,⟨⟨Z292,(R Z4226 u79 79),Z7782,Z292⟩,⟨Z1345,(R Z5215 u79 79),Z1345,Z1345⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5702,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2993,(R Z6840 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4415,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),(R Z5295 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2470 80),Z5809,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6993 u40 40),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z962,(R Z4574 u100 100),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5491,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6070 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3542,(R Z7207 u40 40),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7635 u40 40),Z87⟩,⟨Z1197,(R Z5105 u100 100),Z1197,Z1197⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5619,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2867,Z6726,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4314,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1374,(R (R Z5237 u79 79) u100 100),Z1374,Z1374⟩,⟨(R u45 Z2304 45),(R Z5728 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3031 127),Z6885,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4482 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5423 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z5832 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4622 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1770,Z5517,Z1770,Z1770⟩,⟨(R u84 Z2669 84),Z6134,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3595,(R Z7269 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R Z7663 u40 40),(R u65 Z126 65)⟩,⟨Z1229,Z5135,Z1229,Z1229⟩,⟨Z2171,Z5648,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6759,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4351,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R Z5256 u79 79),Z1407,Z1407⟩,⟨Z2329,(R Z5759 u100 100),Z2329,Z2329⟩,⟨(R u44 Z3060 44),Z6919,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4515 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),Z5450,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),Z5864,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3403,(R Z7110 u40 40),Z3403,Z3403⟩⟩,⟨⟨Z1042,Z4655,Z1042,Z1042⟩,⟨(R u44 Z1832 44),Z5539,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2754,Z6254,Z2754,Z2754⟩,⟨Z3671,Z7356,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7531 u40 40),(R u65 Z26 65)⟩,⟨Z1139,Z4699,Z1139,Z1139⟩,⟨Z1957,Z5569,Z1957,Z1957⟩,⟨Z2781,Z6474,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z250 8),(R Z4206 u79 79),(R Z7742 u40 40),(R u8 Z250 8)⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨Z2232,(R Z5683 u103 103),Z2232,Z2232⟩,⟨Z2979,Z6818,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4395,Z512,Z512⟩,⟨(R u84 Z1448 84),(R Z5281 u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2382,(R Z5786 u100 100),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6971,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z920 84),Z4547,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1638 80),Z5476,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R Z7147 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,Z7592,(R u1 Z44 1)⟩,⟨Z1167,(R Z5066 u79 79),Z1167,Z1167⟩,⟨Z1995,Z5595,Z1995,Z1995⟩,⟨(R Z2836 u103 103),(R Z6610 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4233 u79 79),(R Z7809 u40 40),(R Z296 u72 72)⟩,⟨Z1352,(R Z5222 u79 79),Z1352,Z1352⟩,⟨(R u44 Z2254 44),(R (R Z5709 u100 100) u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2997,Z6845,Z2997,Z2997⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4430 u100 100),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1484 93),(R Z5300 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),(R Z5817 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7003,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4580 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1734,Z5496,Z1734,Z1734⟩,⟨Z2628,Z6086,Z2628,Z2628⟩,⟨Z3563,(R Z7230 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7644 u40 40),(R u1 Z92 1)⟩,⟨Z1201,Z5110,Z1201,Z1201⟩,⟨(R u109 Z2110 109),(R Z5628 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2873,Z6737,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z356 8),Z4328,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1384,(R Z5243 u79 79),Z1384,Z1384⟩,⟨(R u45 Z2312 45),Z5740,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3035,Z6892,Z3035,Z3035⟩⟩,⟨⟨Z671,Z4491,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z5840,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z7060 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4631 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1811,Z5523,Z1811,Z1811⟩,⟨Z2705,Z6154,Z2705,Z2705⟩,⟨Z3616,Z7309,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R Z7689 u40 40),(R u65 Z130 65)⟩,⟨Z1236,Z5145,Z1236,Z1236⟩,⟨Z2182,Z5657,Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6770,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,Z4358,Z466,Z466⟩,⟨Z1412,(R Z5262 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R (R Z5764 u100 100) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3066 44),(R Z6924 u40 40),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4522 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z5907,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,Z7115,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1077 93),Z4663,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5546 u100 100),Z1871,Z1871⟩,⟨Z2758,Z6362,Z2758,Z2758⟩,⟨Z3679,(R Z7371 u40 40),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7542 u40 40),(R u65 Z30 65)⟩,⟨Z1144,Z4704,Z1144,Z1144⟩,⟨Z1965,Z5575,Z1965,Z1965⟩,⟨Z2785,Z6494,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z261 8),(R Z4212 u79 79),(R Z7746 u40 40),(R u8 Z261 8)⟩,⟨Z1327,Z5187,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z5690,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2985,Z6824,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z520 12),Z4403,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u84 Z1457 84),(R (R Z5286 u79 79) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2393 45),Z5796,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3183,Z6976,Z3183,Z3183⟩⟩,⟨⟨Z934,(R (R Z4559 u100 100) u103 103),Z934,Z934⟩,⟨(R u80 Z1649 80),(R Z5482 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2591 49),Z6034,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7602,(R u65 Z64 65)⟩,⟨Z1173,Z5091,Z1173,Z1173⟩,⟨(R Z2000 u40 40),Z5605,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u64 Z2845 64),Z6713,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z300,(R Z4238 u79 79),Z7844,Z300⟩,⟨Z1356,(R Z5226 u79 79),Z1356,Z1356⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5713 u100 100),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3015,Z6853,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z579 12),Z4451,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R Z5305 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2500 49),(R Z5821 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3278 64),(R Z7011 u40 40),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4591 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1755,Z5501,Z1755,Z1755⟩,⟨(R Z2652 u20 20),Z6106,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3570,Z7248,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4123 u79 79),(R Z7652 u40 40),(R u1 Z102 1)⟩,⟨(R u8 Z1209 8),(R Z5117 u100 100),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2133,Z5638,Z2133,Z2133⟩,⟨Z2885,Z6742,Z2885,Z2885⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4334,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1394,(R (R Z5248 u79 79) u100 100),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z5745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3043 127),Z6903,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4499,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),Z5437,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z5850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,Z7066,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4636 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1815 u100 100),Z5528,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2719 113),Z6190,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3632,(R Z7335 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4163,Z7699,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u84 Z1245 84),(R Z5151 u100 100),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2186 u108 108),(R (R Z5664 u100 100) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2958,Z6793,Z2958,Z2958⟩⟩,⟨⟨Z478,Z4370,Z478,Z478⟩,⟨Z1417,(R (R Z5268 u79 79) u100 100),Z1417,Z1417⟩,⟨(R u45 Z2338 45),(R Z5769 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6949,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4527,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5461,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z5958,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,Z7122,Z3460,Z3460⟩⟩,⟨⟨Z1095,Z4678,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6402,Z2768,Z2768⟩,⟨Z3688,Z7492,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7504 u40 40),(R u65 Z19 65)⟩,⟨Z1116,Z4686,Z1116,Z1116⟩,⟨(R Z1945 u40 40),(R Z5559 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2774,Z6449,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z4182,(R Z7709 u40 40),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5158,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),(R Z5670 u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2969,Z6803,Z2969,Z2969⟩⟩,⟨⟨Z505,(R Z4383 u100 100),Z505,Z505⟩,⟨Z1426,(R (R Z5273 u79 79) u100 100),Z1426,Z1426⟩,⟨(R u109 Z2359 109),(R Z5775 u100 100),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3093,Z6956,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4538,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5467 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2574,Z5982,Z2574,Z2574⟩,⟨Z3467,(R Z7129 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,Z7569,(R u1 Z36 1)⟩,⟨Z1149,Z4715,Z1149,Z1149⟩,⟨Z1973,Z5582,Z1973,Z1973⟩,⟨(R u127 Z2815 127),Z6550,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z281,(R Z4219 u79 79),(R Z7771 u40 40),Z281⟩,⟨Z1336,(R (R Z5212 u79 79) u100 100),Z1336,Z1336⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5698,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2990,(R Z6831 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4411,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1472 29),(R Z5292 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5805,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R Z3209 u125 125),(R Z6984 u40 40),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4568 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3536,Z7177,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7625,(R u65 Z69 65)⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5614 u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2855 64),Z6722,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4244 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1362,(R Z5231 u79 79),Z1362,Z1362⟩,⟨(R u45 Z2299 45),Z5722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3028,Z6869,Z3028,Z3028⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z5828 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3283 64),(R Z7045 u40 40),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4607,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1762 u100 100),Z5512,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2663 84),Z6126,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,Z7658,(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R Z5128 u100 100),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2156,Z5644,Z2156,Z2156⟩,⟨Z2893,Z6753,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4346,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5253 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z5754 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,(R Z6909 u40 40),Z3054,Z3054⟩⟩,⟨⟨Z715,Z4507,Z715,Z715⟩,⟨(R u93 Z1530 93),(R Z5444 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),Z5858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3395,Z7107,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4643 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u44 Z1826 44),Z5536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2748,Z6241,Z2748,Z2748⟩,⟨Z3644,(R Z7345 u40 40),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7514 u40 40),(R u65 Z23 65)⟩,⟨Z1131,Z4695,Z1131,Z1131⟩,⟨Z1951,(R Z5563 u103 103),Z1951,Z1951⟩,⟨Z2778,Z6458,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R Z4198 u79 79),Z7736,(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),Z5163,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,Z5677,Z2215,Z2215⟩,⟨Z2975,(R Z6810 u40 40),Z2975,Z2975⟩⟩,⟨⟨(R Z509 u76 76),(R Z4390 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1441 84),(R Z5278 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2363 109),(R Z5781 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6962,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4543,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,(R Z5471 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z5998 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7137 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7580 u40 40),(R u1 Z41 1)⟩,⟨Z1158,(R Z5059 u79 79),Z1158,Z1158⟩,⟨Z1989,Z5592,Z1989,Z1989⟩,⟨(R u127 Z2822 127),Z6582,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z293,(R Z4227 u79 79),Z7788,Z293⟩,⟨Z1346,(R Z5216 u79 79),Z1346,Z1346⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5703,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2994,Z6842,Z2994,Z2994⟩⟩,⟨⟨(R Z564 u79 79),Z4416,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1477 29),(R Z5296 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2476 80),Z5811,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6995,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4575 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6078,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3543,Z7224,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7638,Z88⟩,⟨Z1198,Z5106,Z1198,Z1198⟩,⟨(R (R Z2082 u72 72) u100 100),Z5621,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2869,Z6729,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4316,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1380,(R Z5240 u79 79),Z1380,Z1380⟩,⟨(R u45 Z2305 45),(R Z5729 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u127 Z3032 127),Z6887,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4483 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z5835 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4623 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1788,Z5518,Z1788,Z1788⟩,⟨(R u84 Z2672 84),(R Z6138 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4150 u100 100),(R Z7664 u40 40),(R u65 Z127 65)⟩,⟨Z1231,(R Z5138 u100 100),Z1231,Z1231⟩,⟨Z2172,Z5650,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6767,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z5258 u79 79) u100 100),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z5761 u100 100) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3063 64),Z6920,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4516 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z5451,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),Z5866,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z1044 29),Z4656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),(R Z5542 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2755,Z6274,Z2755,Z2755⟩,⟨Z3672,Z7357,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,Z7534,(R u65 Z27 65)⟩,⟨Z1140,Z4700,Z1140,Z1140⟩,⟨Z1960,Z5572,Z1960,Z1960⟩,⟨Z2782,Z6478,Z2782,Z2782⟩⟩,⟨⟨Z255,(R Z4207 u79 79),(R Z7743 u40 40),Z255⟩,⟨Z1316,Z5179,Z1316,Z1316⟩,⟨Z2234,(R Z5684 u103 103),Z2234,Z2234⟩,⟨Z2982,Z6819,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z513 12),Z4398,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1450 84),(R Z5282 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2383 45),(R Z5790 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6972,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4555 u100 100),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1640 80),Z5477,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2588 49),Z6018,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R Z7148 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,Z7594,(R u1 Z45 1)⟩,⟨Z1169,(R Z5067 u79 79),Z1169,Z1169⟩,⟨Z1996,(R Z5598 u100 100),Z1996,Z1996⟩,⟨Z2840,(R Z6614 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u72 72),(R Z4234 u79 79),(R Z7810 u40 40),(R Z297 u72 72)⟩,⟨Z1353,(R Z5223 u79 79),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5710 u100 100),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2998,(R Z6848 u40 40),Z2998,Z2998⟩⟩,⟨⟨(R u12 Z573 12),(R Z4432 u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R Z5301 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z5818 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3275 64),Z7004,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4583 u100 100),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨Z2649,Z6090,Z2649,Z2649⟩,⟨Z3564,Z7235,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3887,Z7646,(R u1 Z99 1)⟩,⟨Z1203,Z5111,Z1203,Z1203⟩,⟨(R u109 Z2115 109),(R Z5629 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2876,Z6738,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z359 8),(R Z4329 u100 100),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1385,(R Z5244 u79 79),Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z5741,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 Z3037 127),(R Z6893 u40 40),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4495,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5429,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),Z5843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z7062,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4632 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5524 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),Z6170,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3617,(R Z7312 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z4156,Z7691,Z141⟩,⟨(R u84 Z1238 84),(R Z5148 u100 100),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2183 u108 108),Z5659,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2942 u125 125),(R Z6771 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u12 Z471 12),Z4359,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,(R Z5264 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R (R Z5765 u100 100) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3068 44),Z6926,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4523 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z5935,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z7118,Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1082 93),Z4667,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R Z5547 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2760,Z6366,Z2760,Z2760⟩,⟨Z3680,(R Z7372 u40 40),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R Z7543 u40 40),(R u65 Z31 65)⟩,⟨Z1145,Z4710,Z1145,Z1145⟩,⟨Z1966,Z5577,Z1966,Z1966⟩,⟨Z2786,Z6514,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4214 u79 79) u100 100),Z7754,(R u8 Z262 8)⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z5693,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2986,Z6825,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z522 12),Z4406,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),(R (R Z5287 u79 79) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2395 45),Z5798,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6977,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4560 u100 100) u103 103),Z936,Z936⟩,⟨(R Z1654 u128 128),(R Z5483 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2602 113),Z6038,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3527,Z7159,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R Z7607 u40 40),(R u65 Z65 65)⟩,⟨Z1180,(R Z5092 u100 100),Z1180,Z1180⟩,⟨(R Z2001 u40 40),(R Z5608 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2847,Z6714,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z308 8),(R Z4239 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1357,(R (R Z5227 u79 79) u103 103),Z1357,Z1357⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5714 u100 100),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3022 u63 63),(R Z6857 u40 40),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4454,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1490 93),(R Z5307 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z5823 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3279 64),Z7022,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4594,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R Z2653 u20 20),Z6114,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3572,(R Z7249 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,Z7654,(R u1 Z103 1)⟩,⟨(R u8 Z1211 8),Z5118,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨(R Z2888 u128 128),Z6743,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4336,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1395,(R Z5249 u79 79),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z5747,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3044 127),Z6905,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z696,Z4500,Z696,Z696⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,Z5853,Z2522,Z2522⟩,⟨Z3339,(R Z7087 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4638 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1817 u103 103),Z5529,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6194,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z4167,Z7700,Z194⟩,⟨(R Z1251 u72 72),(R Z5152 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2187,(R Z5666 u100 100),Z2187,Z2187⟩,⟨Z2959,Z6794,Z2959,Z2959⟩⟩,⟨⟨Z492,Z4374,Z492,Z492⟩,⟨(R u12 Z1419 12),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2339 45),(R Z5770 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u44 Z3072 44),Z6950,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4530,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z5962,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7124,Z3462,Z3462⟩⟩,⟨⟨Z1107,Z4679,Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z5553,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6414,Z2769,Z2769⟩,⟨Z3715,(R Z7493 u40 40),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7506,(R u65 Z20 65)⟩,⟨Z1117,Z4687,Z1117,Z1117⟩,⟨(R Z1946 u40 40),(R Z5560 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2775,Z6450,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z4183,Z7725,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5159,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),Z5674,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2970,Z6806,Z2970,Z2970⟩⟩,⟨⟨(R Z506 u76 76),(R Z4384 u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1429 12),(R (R Z5274 u79 79) u100 100),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2360 109),(R Z5776 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6957,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4539,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5468 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z5986,Z2575,Z2575⟩,⟨Z3488,Z7131,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R Z7570 u40 40),(R u1 Z37 1)⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨Z1974,Z5584,Z1974,Z1974⟩,⟨Z2817,Z6554,Z2817,Z2817⟩⟩,⟨⟨Z283,(R (R Z4222 u79 79) u103 103),(R Z7772 u40 40),Z283⟩,⟨Z1337,(R Z5213 u79 79),Z1337,Z1337⟩,⟨(R u44 Z2247 44),Z5699,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2991,Z6834,Z2991,Z2991⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4412,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R Z5293 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z5807,Z2435,Z2435⟩,⟨(R u127 Z3254 127),Z6986,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4571 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5489,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6062,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3538,(R Z7180 u40 40),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7633,(R u65 Z70 65)⟩,⟨Z1195,Z5099,Z1195,Z1195⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5615 u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2858 64),(R Z6723 u40 40),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4246 u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1368,(R Z5232 u79 79),Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R Z5725 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,Z6875,Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4471,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5421 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2510 113),(R Z5829 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3284 64),Z7050,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4611,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1763,Z5515,Z1763,Z1763⟩,⟨Z2665,Z6127,Z2665,Z2665⟩,⟨Z3593,(R Z7266 u40 40),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R Z7661 u40 40),(R u65 Z118 65)⟩,⟨(R Z1223 u20 20),Z5132,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6755,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4347,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z5254 u79 79),Z1405,Z1405⟩,⟨(R u109 Z2326 109),(R Z5756 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3055 44),Z6911,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z722,(R Z4513 u100 100),Z722,Z722⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z5860,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4644 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u44 Z1827 44),Z5537,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2749,Z6246,Z2749,Z2749⟩,⟨Z3649,Z7353,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7523 u40 40),(R u65 Z24 65)⟩,⟨Z1133,Z4696,Z1133,Z1133⟩,⟨Z1953,(R Z5564 u103 103),Z1953,Z1953⟩,⟨Z2779,(R Z6462 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z244,(R Z4199 u79 79),Z7737,Z244⟩,⟨(R u93 Z1299 93),(R Z5166 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z5681 u103 103),Z2229,Z2229⟩,⟨Z2976,Z6813,Z2976,Z2976⟩⟩,⟨⟨Z510,(R Z4391 u103 103),Z510,Z510⟩,⟨(R u84 Z1444 84),(R Z5279 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2364 109),(R Z5783 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6965,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4544,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1624 64),Z5474,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2579 49),Z6006,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7588,(R u1 Z42 1)⟩,⟨Z1160,(R (R Z5063 u79 79) u100 100),Z1160,Z1160⟩,⟨Z1990,Z5593,Z1990,Z1990⟩,⟨(R u127 Z2828 127),Z6586,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4230 u79 79),Z7789,(R Z294 u72 72)⟩,⟨Z1348,(R Z5217 u79 79),Z1348,Z1348⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5705,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2995,Z6843,Z2995,Z2995⟩⟩,⟨⟨(R u12 Z567 12),Z4422,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1479 29),(R Z5298 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5812,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6996,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4576 u100 100),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6081,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3545,Z7227,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7640,(R u1 Z89 1)⟩,⟨Z1199,(R Z5107 u103 103),Z1199,Z1199⟩,⟨Z2083,(R Z5626 u103 103),Z2083,Z2083⟩,⟨Z2870,Z6732,Z2870,Z2870⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4318,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1381,(R Z5241 u79 79),Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z5735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3033,Z6889,Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4487,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5426,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z5838,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4627 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨(R Z2675 u100 100),Z6146,(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3614,Z7285,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4152 u100 100),Z7680,(R u65 Z128 65)⟩,⟨(R u84 Z1232 84),Z5139,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2179,(R Z5653 u100 100),Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6768,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4355,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z5260 u79 79) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z5762 u100 100) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6921,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4518,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),Z5452,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),Z5869,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,Z7113,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1070 93),Z4658,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5543 u100 100) u103 103),Z1834,Z1834⟩,⟨Z2756,Z6350,Z2756,Z2756⟩,⟨Z3675,Z7360,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7540 u40 40),(R u65 Z28 65)⟩,⟨Z1142,Z4702,Z1142,Z1142⟩,⟨Z1962,Z5573,Z1962,Z1962⟩,⟨Z2783,Z6482,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z258 8),(R Z4210 u79 79),(R Z7744 u40 40),(R u8 Z258 8)⟩,⟨Z1321,Z5180,Z1321,Z1321⟩,⟨Z2235,(R Z5685 u103 103),Z2235,Z2235⟩,⟨Z2983,Z6820,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z518 12),Z4399,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1452,(R Z5283 u79 79),Z1452,Z1452⟩,⟨(R u45 Z2384 45),(R Z5793 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,Z6973,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z922 84),(R Z4556 u100 100),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1644 80),Z5478,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2589 49),Z6022,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3503,(R Z7149 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R Z7597 u40 40),(R u65 Z62 65)⟩,⟨Z1171,(R Z5068 u79 79),Z1171,Z1171⟩,⟨(R Z1998 u40 40),Z5602,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u64 Z2842 64),Z6654,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z298,(R Z4235 u79 79),Z7834,Z298⟩,⟨Z1354,(R Z5224 u79 79),Z1354,Z1354⟩,⟨(R u44 Z2256 44),(R Z5711 u100 100),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4442,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1486 93),(R Z5303 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),(R Z5819 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3276 64),Z7006,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z988,(R Z4584 u100 100),Z988,Z988⟩,⟨Z1736,Z5499,Z1736,Z1736⟩,⟨(R Z2650 u20 20),Z6102,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3566,(R Z7240 u40 40),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3935 u100 100),Z7647,(R u1 Z100 1)⟩,⟨(R u8 Z1204 8),Z5112,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2121 109),Z5634,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z365 8),(R Z4330 u100 100),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1386,(R Z5245 u79 79),Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3038 127),Z6895,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4496,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5433 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z5844,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4634 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5526,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),Z6182,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3618,Z7332,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4159 u103 103),Z7692,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u84 Z1240 84),(R (R Z5149 u100 100) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2184 u108 108),Z5660,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z472 12),Z4360,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1414,(R Z5265 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R (R Z5766 u100 100) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6946,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4524 u103 103),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z5954,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1083 93),Z4675,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1885 45),(R Z5548 u100 100),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2762,(R Z6370 u40 40),Z2762,Z2762⟩,⟨Z3682,Z7383,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R Z7544 u40 40),(R u65 Z32 65)⟩,⟨Z1146,Z4711,Z1146,Z1146⟩,⟨Z1969,Z5578,Z1969,Z1969⟩,⟨Z2787,Z6534,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4215 u79 79) u100 100),Z7760,(R u8 Z263 8)⟩,⟨Z1329,Z5190,Z1329,Z1329⟩,⟨(R Z2239 u108 108),Z5694,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2987,Z6826,Z2987,Z2987⟩⟩,⟨⟨Z528,Z4407,Z528,Z528⟩,⟨(R u29 Z1468 29),(R (R Z5288 u79 79) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),Z5799,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6979,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z953,(R Z4563 u100 100),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5484 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z7163,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R Z7608 u40 40),(R u65 Z66 65)⟩,⟨Z1184,Z5093,Z1184,Z1184⟩,⟨(R Z2002 u40 40),(R Z5610 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u64 Z2849 64),Z6715,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4240 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1358,(R Z5228 u79 79),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5715 u100 100),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3023,(R Z6858 u40 40),Z3023,Z3023⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4456,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1491 93),(R Z5308 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z5824 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),Z7024,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4599,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1759 u100 100),Z5504,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2654 u20 20),Z6118,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3574,Z7251,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,Z7655,(R u1 Z104 1)⟩,⟨(R u8 Z1215 8),Z5121,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2150 44),Z5640,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2890 u128 128),Z6745,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4338 u103 103),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1396,(R (R Z5250 u79 79) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z5748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,Z6906,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z708 80),Z4502,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1527 93),Z5439,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),Z5854,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4639 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u44 Z1820 44),Z5530,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2731 u125 125),Z6198,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3639,Z7340,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4175,(R Z7706 u40 40),(R u1 Z195 1)⟩,⟨Z1254,(R Z5153 u100 100),Z1254,Z1254⟩,⟨(R Z2188 u108 108),(R Z5667 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,Z6797,Z2962,Z2962⟩⟩,⟨⟨Z495,Z4378,Z495,Z495⟩,⟨Z1420,(R (R Z5270 u79 79) u100 100),Z1420,Z1420⟩,⟨(R u109 Z2356 109),(R Z5771 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R Z6951 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5464 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z5966,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7125,Z3463,Z3463⟩⟩,⟨⟨Z1108,Z4680,Z1108,Z1108⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨Z2770,(R Z6418 u40 40),Z2770,Z2770⟩,⟨Z3716,Z7501,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7509,(R u65 Z21 65)⟩,⟨Z1119,Z4688,Z1119,Z1119⟩,⟨(R Z1948 u40 40),(R Z5561 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,Z6451,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u79 79),(R Z7733 u40 40),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5161,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z5675,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2972,Z6807,Z2972,Z2972⟩⟩,⟨⟨(R Z507 u76 76),Z4387,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1432 12),(R (R Z5275 u79 79) u100 100),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2361 109),(R Z5777 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),Z6959,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z883,Z4540,Z883,Z883⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5469 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2576 49),Z5990,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z7132,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,Z7578,(R u1 Z38 1)⟩,⟨Z1154,Z4723,Z1154,Z1154⟩,⟨Z1975,Z5587,Z1975,Z1975⟩,⟨(R u127 Z2818 127),(R Z6570 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z290,(R (R Z4223 u79 79) u103 103),(R Z7773 u40 40),Z290⟩,⟨Z1343,(R (R Z5214 u79 79) u103 103),Z1343,Z1343⟩,⟨(R u44 Z2248 44),Z5700,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2992,Z6839,Z2992,Z2992⟩⟩,⟨⟨(R Z562 u76 76),Z4414,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5294 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5808,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u127 Z3255 127),Z6992,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4572 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3540,Z7182,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7634,(R u65 Z71 65)⟩,⟨Z1196,Z5103,Z1196,Z1196⟩,⟨(R (R Z2080 u72 72) u103 103),Z5618,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2863 u40 40),Z6725,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4247 u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,(R Z5233 u79 79),Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z5726 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3030 127),Z6876,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4479,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R Z5830 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7055,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4615,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u84 Z2667 84),Z6130,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3594,(R Z7267 u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R Z7662 u40 40),(R u65 Z125 65)⟩,⟨(R u84 Z1228 84),Z5134,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2170,Z5647,Z2170,Z2170⟩,⟨Z2916,(R Z6756 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R Z5255 u79 79),Z1406,Z1406⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5758 u100 100),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 Z3057 64),Z6918,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4514 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),Z5863,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,Z7109,Z3399,Z3399⟩⟩,⟨⟨(R u84 Z1041 84),Z4651,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1828,Z5538,Z1828,Z1828⟩,⟨Z2750,Z6250,Z2750,Z2750⟩,⟨Z3651,(R Z7354 u40 40),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7526,(R u65 Z25 65)⟩,⟨Z1137,Z4698,Z1137,Z1137⟩,⟨Z1954,Z5567,Z1954,Z1954⟩,⟨Z2780,Z6470,Z2780,Z2780⟩⟩,⟨⟨Z247,(R Z4202 u79 79),Z7738,Z247⟩,⟨Z1304,(R Z5169 u103 103),Z1304,Z1304⟩,⟨Z2230,(R Z5682 u103 103),Z2230,Z2230⟩,⟨Z2978,Z6815,Z2978,Z2978⟩⟩,⟨⟨(R Z511 u76 76),Z4394,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1446,(R Z5280 u79 79),Z1446,Z1446⟩,⟨(R u109 Z2365 109),(R Z5784 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6966,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨(R Z1627 u16 16),Z5475,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2586 49),Z6010,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R Z7146 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7589 u40 40),(R u1 Z43 1)⟩,⟨Z1161,(R Z5064 u79 79),Z1161,Z1161⟩,⟨Z1994,Z5594,Z1994,Z1994⟩,⟨(R u127 Z2831 127),(R Z6606 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4231 u79 79),(R Z7803 u40 40),(R Z295 u72 72)⟩,⟨Z1349,(R Z5219 u79 79),Z1349,Z1349⟩,⟨(R u44 Z2253 44),(R Z5708 u100 100),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2996,Z6844,Z2996,Z2996⟩⟩,⟨⟨(R u12 Z568 12),Z4426,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R Z5299 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),Z5814,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7001 u40 40),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4579 u100 100),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1723,Z5495,Z1723,Z1723⟩,⟨Z2626,Z6082,Z2626,Z2626⟩,⟨Z3547,Z7229,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,Z7643,(R u1 Z91 1)⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z5627 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6736,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z354 8),Z4326,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,(R Z5242 u79 79),Z1383,Z1383⟩,⟨(R u45 Z2310 45),Z5739,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3034,Z6891,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4490,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5427,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z5839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,Z7059,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4630 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1791,(R Z5522 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2682 49),Z6150,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,Z7688,(R u65 Z129 65)⟩,⟨(R u84 Z1234 84),Z5142,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2180,(R Z5655 u103 103),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6769,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1411,(R Z5261 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3065 64),Z6922,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z750,Z4520,Z750,Z750⟩,⟨(R u93 Z1536 93),(R Z5454 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2549 113),Z5883,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,Z7114,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1076 93),Z4659,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1838 44),(R Z5545 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2757,Z6354,Z2757,Z2757⟩,⟨Z3677,Z7364,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R Z7541 u40 40),(R u65 Z29 65)⟩,⟨Z1143,Z4703,Z1143,Z1143⟩,⟨Z1963,Z5574,Z1963,Z1963⟩,⟨Z2784,Z6486,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z259 8),(R Z4211 u79 79),(R Z7745 u40 40),(R u8 Z259 8)⟩,⟨Z1322,Z5181,Z1322,Z1322⟩,⟨(R Z2236 u108 108),Z5689,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2984,(R Z6821 u40 40),Z2984,Z2984⟩⟩,⟨⟨(R u12 Z519 12),Z4402,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1454 84),(R (R Z5285 u79 79) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2386 45),(R Z5794 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3169 64),(R Z6974 u40 40),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z927,(R (R Z4558 u100 100) u103 103),Z927,Z927⟩,⟨(R u80 Z1646 80),Z5479,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2590 49),Z6030,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,(R Z7150 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,Z7600,(R u65 Z63 65)⟩,⟨Z1172,(R Z5070 u79 79),Z1172,Z1172⟩,⟨(R Z1999 u40 40),Z5604,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2844,Z6674,Z2844,Z2844⟩⟩,⟨⟨(R Z299 u72 72),(R Z4236 u79 79),Z7835,(R Z299 u72 72)⟩,⟨Z1355,(R (R Z5225 u79 79) u100 100),Z1355,Z1355⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5712 u100 100),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3009,Z6851,Z3009,Z3009⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4447,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1487 93),(R Z5304 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),(R Z5820 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3277 64),(R Z7010 u40 40),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4590 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1737,Z5500,Z1737,Z1737⟩,⟨(R Z2651 u20 20),Z6105,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3568,Z7245,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4122 u79 79),Z7650,(R u1 Z101 1)⟩,⟨Z1205,Z5113,Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z5635,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,(R Z6740 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4332 u100 100),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1390,(R Z5247 u79 79),Z1390,Z1390⟩,⟨(R u109 Z2315 109),Z5744,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3042 127),Z6896,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4498,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z5847,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,Z7064,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4635 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5527,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),Z6186,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,Z7333,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4162,(R Z7697 u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1242,(R Z5150 u100 100),Z1242,Z1242⟩,⟨(R Z2185 u108 108),(R Z5663 u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2952,Z6776,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z475 12),Z4362,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),(R Z5266 u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2337 45),(R Z5768 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3070 64),Z6948,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4526,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1556 29),Z5460,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z5957,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7120 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z1091,Z4676,Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z5549 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6382,Z2764,Z2764⟩,⟨Z3684,Z7390,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3799,Z7559,(R u65 Z34 65)⟩,⟨Z1147,Z4712,Z1147,Z1147⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨Z2797,(R Z6538 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z267,(R (R Z4216 u79 79) u100 100),Z7761,Z267⟩,⟨Z1330,(R Z5208 u79 79),Z1330,Z1330⟩,⟨(R Z2240 u108 108),Z5695,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2988,Z6827,Z2988,Z2988⟩⟩,⟨⟨Z531,Z4408,Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R Z5289 u79 79) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z5803,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6980,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z954,(R Z4564 u100 100),Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5485 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6050,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7165,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7609 u40 40),(R u65 Z67 65)⟩,⟨Z1186,(R Z5094 u103 103),Z1186,Z1186⟩,⟨Z2003,(R Z5612 u100 100),Z2003,Z2003⟩,⟨(R u64 Z2851 64),Z6718,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4242 u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1359,(R Z5229 u79 79),Z1359,Z1359⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5719,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3024 u63 63),(R Z6859 u40 40),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4459,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1493 93),(R Z5310 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z5825 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3281 64),Z7028,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z4603,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1760 u100 100),Z5506,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2659,Z6121,Z2659,Z2659⟩,⟨Z3575,(R Z7257 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,Z7656,(R u65 Z115 65)⟩,⟨Z1216,Z5123,Z1216,Z1216⟩,⟨(R u44 Z2151 44),Z5641,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2891 u128 128),Z6748,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4340 u103 103),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1401,(R Z5251 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z5750,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,Z6907,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z711 80),Z4503,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1528 93),Z5440,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7099 u40 40),Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4640 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1821,(R Z5532 u100 100),Z1821,Z1821⟩,⟨Z2734,Z6214,Z2734,Z2734⟩,⟨Z3641,Z7341,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4178,(R Z7707 u40 40),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),(R Z5154 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z5668 u100 100),Z2189,Z2189⟩,⟨Z2965,(R Z6798 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z503,Z4379,Z503,Z503⟩,⟨(R u12 Z1423 12),(R (R Z5271 u79 79) u100 100),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2357 109),(R Z5772 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,Z6953,Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4534,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z5974,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7126,Z3464,Z3464⟩⟩,⟨⟨Z1111,Z4682,Z1111,Z1111⟩,⟨Z1931,Z5556,Z1931,Z1931⟩,⟨Z2771,Z6430,Z2771,Z2771⟩,⟨Z3718,Z7502,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30153 ok30153)
