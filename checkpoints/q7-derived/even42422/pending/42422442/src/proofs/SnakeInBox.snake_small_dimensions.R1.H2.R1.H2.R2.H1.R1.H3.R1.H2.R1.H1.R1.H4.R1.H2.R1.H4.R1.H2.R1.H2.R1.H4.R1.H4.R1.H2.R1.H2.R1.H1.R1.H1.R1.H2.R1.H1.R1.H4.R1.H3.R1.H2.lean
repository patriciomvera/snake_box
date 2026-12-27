import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 1130538755930636302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 8707745990788493377558) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731940491) (lf 819754099167117364) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1130537659237564472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 1153056753127964720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 16980123837) (lf 1080969471202017344) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1153003976569045000) (lf 8523620447) (lf 8523620447)) (lf 70926889525345)) (node (node (lf 253969) (lf 8264916051025648255006) (lf 253969) (lf 253969)) (node (lf 8412670170696942895236) (lf 1135024762163740750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9445480641351349747726) (lf 1892455) (lf 1892455)) (lf 3359035))) (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 8265096202707324796972) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 137998776008726) (lf 6510190665) (lf 6510190665)) (node (lf 140203907735787) (lf 9445804904922567524374) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603766799) (lf 1144014371850010678) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957911) (lf 109963242962996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1130537660177088582) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 8560181070686570725444) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 8264852992934283558928) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 882806686598234120) (lf 141302345490649) (lf 141302345490649)) (lf 1157564759124213952)) (node (node (lf 10773348923200854310916) (lf 8855256897381701435422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528773) (lf 131956428636256) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 9445831922122285285390) (lf 16040911015) (lf 16040911015)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 1135014319085289502) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 9371756733043346669614) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 1130533259848810532) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 8781695104366632828964) (lf 7584211049) (lf 7584211049))) (node (node (lf 783713206245908614) (lf 963880284506996808) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362543159) (lf 7527136373262611120182) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671304) (lf 1130538762238869612) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056435) (lf 9076861042636729712710) (lf 2056435) (lf 2056435))) (node (node (lf 3825393673) (lf 7527091316375616405520) (lf 3825393673) (lf 3825393673)) (node (lf 8657575985) (lf 123158724870216) (lf 8657575985) (lf 8657575985)) (node (lf 1925351) (lf 1062958370958917640) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 11745419399) (lf 10603839518) (lf 11745419399) (lf 11745419399)) (node (lf 7047159881) (lf 137999849668616) (lf 7047159881) (lf 7047159881)) (node (lf 15638241481) (lf 9002839851673342902292) (lf 15638241481) (lf 15638241481)) (lf 3440987))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 900815588220796974) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 101158828245019) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 1071964470836232240) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473609) (lf 1144026466477916236) (lf 3288473609) (lf 3288473609)) (node (lf 2056381) (lf 9371909859828724056118) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 891794094777597960) (lf 8389402717) (lf 8389402717)) (lf 115457138711704186097745982)) (node (node (lf 14832607373) (lf 112159850332176) (lf 14832607373) (lf 14832607373)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1108019656671526920) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 15570763940) (lf 7895990184446622285868) (lf 15570763940) (lf 15570763940)) (node (lf 13758980235) (lf 137998104920076) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 828744798566744086) (lf 68727060930637) (lf 68727060930637)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 878288798419763216) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 7896107278036934131756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731087) (lf 137998641790996) (lf 7449731087) (lf 7449731087)) (node (lf 9298226494919463764140) (lf 9076689879462610255894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472331) (lf 1008905283517022260) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1130512371275055172) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461525) (lf 8560181064089500958776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 1135039058432458864) (lf 12147925125) (lf 12147925125)) (node (lf 1548461) (lf 8265096213702441074752) (lf 1548461) (lf 1548461)) (node (lf 8523604047) (lf 1044925280483049480) (lf 8523604047) (lf 8523604047)) (lf 141304359002353)) (node (node (lf 6509813777) (lf 7527055295275178770462) (lf 6509813777) (lf 6509813777)) (node (lf 56630687948871) (lf 16107044942) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 1152999578522746894) (lf 7047274535) (lf 7047274535)) (lf 3522875))) (node (node (node (lf 872488965) (lf 878296495940796446) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510190609) (lf 1130531059885998102) (lf 6510190609) (lf 6510190609)) (node (lf 140203907735727) (lf 828752495148138532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370651179753903570950) (lf 107215269249088) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101717107859607) (lf 112162266251316) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1130533263338471512) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 8560262135479863541828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 783705505234534416) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114341567) (lf 918844280381472840) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 1062950674377408520) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195139)) (node (node (lf 11611185285) (lf 8265006123018195828766) (lf 11611185285) (lf 11611185285)) (node (lf 5973286983) (lf 139653010145376) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266164902) (lf 8781325800401094754324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 864785697394393132) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688721) (lf 7896026214343152943150) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 1153059504323035172) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 7969822193439333613606) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140973581) (lf 13423370312) (lf 1140973581) (lf 1140973581)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1153059509289091182) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 9076870059731589120088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 466965) (lf 100065222246416) (lf 466965) (lf 466965)) (node (lf 106115624304824) (lf 138551887888456) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1044953867785797640) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 15503515783) (lf 8855401012569777553438) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125765) (lf 138001057775624) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 8707754996888236507156) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 1006739467) (lf 810743601377476654) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 9298059828740921819182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 138003205521456) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663525096) (lf 1153030364848504880) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731948684) (lf 1597518) (lf 9731948684) (lf 9731948684)) (node (lf 2056371) (lf 9372026953419035902006) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1071938082556772360) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)) (node (node (lf 14765490316) (lf 9664315408) (lf 14765490316) (lf 14765490316)) (node (lf 97926090784102505085681668) (lf 123158993305676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 9002749775282748817420) (lf 6778560549) (lf 6778560549)) (lf 3457327)) (node (node (lf 11611234443) (lf 9297942734051098345516) (lf 11611234443) (lf 11611234443)) (node (lf 7315497029) (lf 1130531059214909452) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630630988) (lf 1071939182068629526) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342711)))) (node (node (node (node (lf 1597573) (lf 878297594512916496) (lf 1597573) (lf 1597573)) (node (lf 1062952877763625100) (lf 9371846803936382615596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583948877) (lf 1130533258775068692) (lf 7583948877) (lf 7583948877)) (node (lf 69826572574799) (lf 8707908120375079010326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11611021453) (lf 1144013272338382900) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508503) (lf 139649654702126) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 8781623057767711047736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 8855401031261475225664) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 101158828245000) (lf 17114603743) (lf 17114603743)) (lf 141304358904001)) (node (node (lf 794689) (lf 95668115193886) (lf 794689) (lf 794689)) (node (lf 127008023060679) (lf 117661971955796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 7969885230639977381902) (lf 7986798631) (lf 7986798631)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 900827138461597726) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 138550008840236) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096273) (lf 1130538756467507222) (lf 7584096273) (lf 7584096273)) (node (lf 9372026984762366017710) (lf 1044925280483147812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 1080962874132250676) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1130534363923857512) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 9076861041537218084932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 9371729694952907980816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 9371864833728054919240) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 972885277557686280) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 15369281669) (lf 7822338308443889827870) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 9372081028500401651824) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 828743699055116308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211601))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446929) (lf 9371765740242601426990) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 1130512369261789222) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194609) (lf 8707908129171172032550) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473615) (lf 112161125417036) (lf 3288473615) (lf 3288473615)) (node (lf 499755) (lf 8855355989767643299894) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1062926485121237000) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 8781713156148537688168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5973155861) (lf 105562780467216) (lf 5973155861) (lf 5973155861)) (node (lf 140750441922744) (lf 13690847308) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 1062977062656868360) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 12416508069) (lf 131951999451166) (lf 12416508069) (lf 12416508069)) (node (lf 118760746303684) (lf 138004279394312) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819)) (lf 3228009))) (node (node (node (lf 13624254603) (lf 918829992434565166) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 9298077843139431333934) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 138005084799024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1153049056546455600) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187982) (lf 14228414548) (lf 1187982) (lf 1187982)) (node (lf 4362575917) (lf 918839882334961728) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 828744798566531080) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 9298239989218691383372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445)) (lf 3375413)) (node (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 1130538755796418572) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 7305739397988488773654) (lf 132507057873069) (lf 132507057873069)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 107212048023568) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 8855355984270085161004) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302198289) (lf 1130493676490096662) (lf 5302198289) (lf 5302198289)) (node (lf 69826438094895) (lf 9003074039953478221846) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758472325) (lf 1080971125167358006) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 7527136372163099492404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1130522267014070342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 9076861034940148318264) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832446984211) (lf 1144052856904466556) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309023) (lf 9298167925027583557696) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 129749620228104) (lf 17114587295) (lf 17114587295)) (lf 141304224555201)) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 123159664394326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 9003056021156922195982) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 963877533244899358) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 810743595673223214) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473472743178256) (lf 1130511269615927332) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1144045712696983726) (lf 1107975676205858852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6420178585566483398790) (lf 1144021520621748288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638600) (lf 1130534364192292972) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1024123) (lf 9076770970644182138950) (lf 1024123) (lf 1024123))) (node (node (lf 5972877333) (lf 8264952072126085890064) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 13422411848) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1098986069003108360) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 10847144907794593103878) (lf 112160789856286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 137998104625160) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 1062930883168043028) (lf 132506789404873) (lf 132506789404873)) (lf 3490133))) (node (node (node (lf 4765048839) (lf 963864889196724268) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 8855301942174068244526) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1130534359494672422) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107241) (lf 972878680487821360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 13691543628) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558540946620442) (lf 12214452278) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 675621309442588680) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9076870070726705397868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5973155849) (lf 8855337954478412857360) (lf 5973155849) (lf 5973155849)) (node (lf 581699) (lf 8265096220299510841420) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1099008059235991560) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 12349391012) (lf 139648580960286) (lf 12349391012) (lf 12349391012)) (node (lf 127557845983428) (lf 138005219033096) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 747680004737122326) (lf 1941613) (lf 1941613)) (lf 3162479))) (node (node (node (lf 909820592747806859) (lf 1080971124630487086) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 1080959575597367342) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 1130512370469748792) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1108016358136594480) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1135024764781297750) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 1062931982679457800) (lf 1810637) (lf 1810637)) (lf 70927023841345)) (node (node (lf 122056462221454) (lf 131951059927056) (lf 122056462221454) (lf 122056462221454)) (node (lf 125908377247941) (lf 1080980466318344270) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 738668407435853838) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 59926672416805) (lf 8264961094718503436332) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 1130511268139532302) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 9002839852772854530070) (lf 139104396091597) (lf 139104396091597)) (lf 3473789))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1130485979774369812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 9076680872263355498518) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743115) (lf 900827139937992756) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 1107986671322202139) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 7305793459875714990136) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704687637) (lf 1144037461594194016) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 12885540928) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 90163174998024) (lf 6376054863) (lf 6376054863)) (lf 70926889525313)) (node (node (lf 532511) (lf 8855211861385427648542) (lf 532511) (lf 532511)) (node (lf 8412670172895966150788) (lf 1080987063388209230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1071934784022118414) (lf 7449944167) (lf 7449944167)) (lf 3391803))) (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (node (lf 91277957880799342247591950) (lf 116559775957036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7583932489) (lf 1130504671606538262) (lf 7583932489) (lf 7583932489)) (node (lf 132507192090799) (lf 9076897045045469675542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43432789811215) (lf 900827140743299136) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 9371846808334429126708) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 1130538759688732742) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 8707755023276515573828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 8855148803294062952464) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 138551351017536) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 891813885987192840) (lf 141302345474265) (lf 141302345474265)) (lf 9482770506746634698944)) (node (node (lf 10773348927598900822020) (lf 100066161770526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 9298240000213807661152) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 6789077440436839301140) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 1144003926154002462) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 7379517380278345973806) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 9076861023945032040484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 1080973869248479299) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 864791189248278582) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 1153059509154873452) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 9445840960107865620550) (lf 2056427) (lf 2056427))) (node (node (lf 5972877321) (lf 819734302253563920) (lf 5972877321) (lf 5972877321)) (node (lf 96718788228421268288241712) (lf 131954818023496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 1071965570347876360) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 15503581351) (lf 1144001175227056158) (lf 15503581351) (lf 15503581351)) (node (lf 5973286921) (lf 3221446664) (lf 5973286921) (lf 5973286921)) (node (lf 16175145161) (lf 7305793440084505690132) (lf 16175145161) (lf 16175145161)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 1135001675037114412) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 7822320302841473335342) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 138001057775664) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 1098986069003108400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 139273) (lf 131952334995534) (lf 139273) (lf 139273)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 972858889278226440) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718)) (node (node (lf 12617678988) (lf 9298077826646756917264) (lf 12617678988) (lf 12617678988)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 639588116121894924) (lf 7315693605) (lf 7315693605)) (lf 3440941)) (node (node (lf 1400875) (lf 8264925065921484406828) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 1130504670935449612) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 891795194289455126) (lf 68727060930605) (lf 68727060930605)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 8855337969871575646252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 1130511268542185492) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 9445624760937472376854) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9731940485) (lf 12080930868) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 9371954891426951331886) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130522266879852612) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 8707755016679445807160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 1135039060579942512) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 8855392024062220468288) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1062939679260966920) (lf 6375989279) (lf 6375989279)) (lf 141304359002337)) (node (node (lf 6510092319) (lf 783713201815928862) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821735768226848834) (lf 1135039055815114830) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 9002839848374808018958) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 878297595452440606) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 9298167914032467279916) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583932433) (lf 1130533258909286422) (lf 7583932433) (lf 7583932433)) (node (lf 140203773485231) (lf 882795691481890852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723237347941498886) (lf 963877535526600768) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 1130534362850115672) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 9002983993249698086980) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870386419851410) (lf 8264925050528321617936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1071957873766367240) (lf 140752589668572) (lf 140752589668572)) (lf 3219847)) (node (node (lf 15369347237) (lf 8855301933377975222302) (lf 15369347237) (lf 15369347237)) (node (lf 7047028807) (lf 9372081019704308629600) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 9002686729286012026900) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 878307491996762156) (lf 1543577607) (lf 1543577607)) (node (lf 35737416605713) (lf 8264961095818015064110) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734814781461) (lf 137999849750566) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194665) (lf 9002839861568947552294) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 1135017070347386952) (lf 1140973577) (lf 1140973577)) (node (lf 12953526453) (lf 918834384776822838) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1153059509691744372) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 9445804941206451241048) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 729109) (lf 7527136352371890192400) (lf 729109) (lf 729109)) (node (lf 1153027620231151800) (lf 139651399532616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1062968266563715080) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 100617059360903) (lf 117658348077086) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 138001863180296) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 9002983966861419020308) (lf 16040960235) (lf 16040960235)) (lf 3309923))) (node (node (node (lf 80396297311661228071944203) (lf 864786796906020910) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 9371846805035894243374) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 138004279394352) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1098997064119550000) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948684) (lf 138549404860494) (lf 9731948684) (lf 9731948684)) (node (lf 2056363) (lf 900825483825446976) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1098959680723648520) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106302)) (node (node (lf 120958896734348) (lf 1143993478645661712) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681079912863791333380) (lf 9298167931624653324364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1098955282677366796) (lf 15906709733) (lf 15906709733)) (lf 3178801)) (node (node (lf 15772000427) (lf 7379508371979579588652) (lf 15772000427) (lf 15772000427)) (node (lf 5167947789) (lf 1130533258238197772) (lf 5167947789) (lf 5167947789)) (node (lf 110016382146554406048989228) (lf 1098960780235505686) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 819744752043212816) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 918828887218683948) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 1130534358286712852) (lf 5302231057) (lf 5302231057)) (node (lf 69826572574767) (lf 9076843001849941131286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758505101) (lf 878307492667850806) (lf 13758505101) (lf 13758505101)) (node (lf 30239992635415) (lf 9372080992216517935150) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1130537660042870852) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513849524) (lf 9002983986652628320312) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3691241495) (lf 17046986878) (lf 3691241495) (lf 3691241495)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 107756703318024) (lf 15101321375) (lf 15101321375)) (lf 141304358772929)) (node (node (lf 303139) (lf 9371729702649489375262) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 123159530176596) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 8560181040999756775438) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 918823944785068062) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 139649520484396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644405983100600336) (lf 1153059503383511062) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1080995317913796782) (lf 1062939679261065252) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 12080234548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 1130537662458789992) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050110474928310) (lf 8560262136579375169606) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 188437) (lf 7084360451406527102992) (lf 188437) (lf 188437)) (node (lf 17114325167) (lf 963880277192065096) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 1044942872669356040) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 7896125284738862252062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 139654889193596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 882786895388868628) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 4764852231) (lf 4764852231)) (node (lf 11216124826914795126800) (lf 7527136368864564609070) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327135043605) (lf 1130522264866586662) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969257) (lf 9076861025044543668262) (lf 8657969257) (lf 8657969257))) (node (node (lf 139279) (lf 112163272900684) (lf 139279) (lf 139279)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 78068546912264) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 9076861061328427384936) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 466953) (lf 9298023783451228373008) (lf 466953) (lf 466953)) (node (lf 140750441906360) (lf 1135019264605536332) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 1099005860212703240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 15637733541) (lf 9298239963929923944478) (lf 15637733541) (lf 15637733541)) (node (lf 127556839325892) (lf 138004547862536) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 9445795896623801139220) (lf 16040943787) (lf 16040943787)) (lf 3309929))) (node (node (node (lf 11476787339) (lf 107214061289518) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9371864819434403758126) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 138005219033136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 1071986461069115440) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187980) (lf 14228676692) (lf 1187980) (lf 1187980)) (node (lf 8389140541) (lf 7896125303430559924288) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 882787994900283400) (lf 16980353237) (lf 16980353237)) (lf 2105473)) (node (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 112713432342661) (lf 138552156323916) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 675618012652552206) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1130493675953225742) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 7969822184643240591382) (lf 139104396091621) (lf 139104396091621)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 7584096335) (lf 1130494776001740822) (lf 7584096335) (lf 7584096335)) (node (lf 110620845065368920025317422) (lf 9076861016248450646038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13758734477) (lf 12215148598) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1130531063107223622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 9445831945212029468728) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 7084261372214724771856) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9371954901322555981888) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 130849266073608) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 1400995) (lf 7527091324072197799966) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 131955757547606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 1008895937332641822) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 7896017207143898185774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1130512369127571492) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1153011673150652452) (lf 1974385) (lf 1974385))) (node (node (lf 711647915559436422) (lf 918844288233209928) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515577) (lf 9371954894725486215220) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 1130537662727225452) (lf 123159866687700) (lf 123159866687700)) (node (lf 1040507) (lf 8707908146763358076998) (lf 1040507) (lf 1040507))) (node (node (lf 188425) (lf 8855247882485865283600) (lf 188425) (lf 188425)) (node (lf 4362543153) (lf 1144024264971239496) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1107993268392067080) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 10847144912192639614982) (lf 9298077834343338311710) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 137998238859272) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 1071938082557001748) (lf 16175145191) (lf 16175145191)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 1008900885470511148) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 105564793733166) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130537658029604902) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363565) (lf 1098979471933243440) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140957193) (lf 13691805772) (lf 1140957193) (lf 1140957193)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 81367081844744) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9445804952201567518828) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 109960827043856) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 8855392030659290234956) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1108015258624950280) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 127555698213028) (lf 6641611587432091074604) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302231115) (lf 140754333728776) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 8707610882799672016918) (lf 68726792478797) (lf 68726792478797)) (lf 3285391))) (node (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 11677581358) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1130531062167699512) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 1153052355081388080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 9298077853035035983936) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 1071939182068416520) (lf 2072797) (lf 2072797)) (lf 70927023743073)) (node (node (lf 122058542669974) (lf 138548129792016) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412670172896167502018) (lf 14227767374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 9002749776382260445198) (lf 16443547813) (lf 16443547813)) (lf 3408183)) (node (node (lf 59926672416781) (lf 7527136367765052981292) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 1130512367651176462) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 9076626829067826954262) (lf 139104396091565) (lf 139104396091565)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 900814488709169196) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1130493676355878932) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 9445615753738217619478) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787531) (lf 98966985883700) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 9371909855430677545006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 1130538758749208632) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576213) (lf 8560172056890246201400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (node (lf 1548469) (lf 1135012667535769664) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 882795691481792520) (lf 8523604055) (lf 8523604055)) (lf 70926889394241)) (node (node (lf 794655) (lf 94568603549726) (lf 794655) (lf 794655)) (node (lf 1630279) (lf 15033172046) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1098956382188994574) (lf 7986815079) (lf 7986815079)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167980561) (lf 1130511268676403222) (lf 5167980561) (lf 5167980561)) (node (lf 140203907735783) (lf 9445840933719586553878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863553039) (lf 918841539252813888) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091751) (lf 8265060178308352278580) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 1153059506604736582) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 9002902928456405270596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 86871082516496) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 972878680487821320) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564758318907584)) (node (node (lf 88255274414894044026257412) (lf 7527136360068471586846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 9372026976508780085344) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 7969669061156398088212) (lf 16577781927) (lf 16577781927)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 7527091332868290822190) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309182611) (lf 1130537657895387172) (lf 16309182611) (lf 16309182611)) (node (lf 8657969263) (lf 1098969576328527910) (lf 8657969263) (lf 8657969263))) (node (node (lf 1187857) (lf 1080973874818842696) (lf 1187857) (lf 1187857)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 1130537662861443182) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 8707908156658962727000) (lf 2072701) (lf 2072701))) (node (node (lf 5973155863) (lf 8264961079325340647440) (lf 5973155863) (lf 5973155863)) (node (lf 141300197744825) (lf 9298239987019668127816) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 1098987168514752520) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 12282290311) (lf 116558836432926) (lf 12282290311) (lf 12282290311)) (node (lf 7047028745) (lf 8254783496) (lf 7047028745) (lf 7047028745)) (node (lf 1080992019110461640) (lf 9002893894868871446548) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 1135014320024813612) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 8855337970971087274030) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 138001863180336) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663541484) (lf 1098987168514752560) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288473609) (lf 131954482479182) (lf 3288473609) (lf 3288473609)) (node (lf 2056383) (lf 9371954895824997842998) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1044916484389896200) (lf 8389369941) (lf 8389369941)) (lf 141304358953199)) (node (node (lf 14765162636) (lf 1008885487811280912) (lf 14765162636) (lf 14765162636)) (node (lf 46734412161093) (lf 9298122895628379537484) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 9002650696090946486284) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130511268005314572) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1044917583901753366) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 878296495001272336) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 109962706092076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231113) (lf 1130512368053829652) (lf 5302231113) (lf 5302231113)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1130531062973005892) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 9076689898154307928120) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 1144046257687216240) (lf 14295670933) (lf 14295670933)) (node (lf 2072765) (lf 116561118134336) (lf 2072765) (lf 2072765)) (node (lf 8523603999) (lf 91262686642184) (lf 8523603999) (lf 8523603999)) (lf 141304359002305)) (node (node (lf 532497) (lf 8264925058224903012382) (lf 532497) (lf 532497)) (node (lf 98531217785703672605851654) (lf 16912449614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 9076626824669780443150) (lf 7449927719) (lf 7449927719)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 878301993499017246) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 9371954890327439704108) (lf 105015105872015) (lf 105015105872015)) (node (lf 7584096329) (lf 1130534358420930582) (lf 7584096329) (lf 7584096329)) (node (lf 140203773452463) (lf 891802890870849572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87420906365067) (lf 1008911880586788928) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669463) (lf 963869282075787316) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 1153059507812696152) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 9076770969544670511172) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870385950048390) (lf 8855220860888101011472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 112163608428616) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 1098979471933243400) (lf 140752589668568) (lf 140752589668568)) (lf 3350935)) (node (node (lf 12148056197) (lf 105563719991326) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 138554572243056) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960349040712) (lf 9445408587055846572052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 900814494413422636) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446957) (lf 8855256906177794457646) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327403610181) (lf 1130504672680280102) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 9076626837863919976486) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854089) (lf 1144024267454660680) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897460) (lf 7896125297933001785398) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 1153059509825962102) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 9445831962804215513176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825377289) (lf 7822284257551779889168) (lf 3825377289) (lf 3825377289)) (node (lf 1153027620231151800) (lf 963882476215320652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1071975465952673800) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 127005875364007) (lf 8855446048566051340318) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 138001997414408) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 8707908119275567382548) (lf 15906726091) (lf 15906726091)) (lf 3178857))) (node (node (node (lf 9597722763) (lf 900815593925050414) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 8265060175009817395246) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 138004547862576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395719213236274) (lf 1062977062656868400) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731948684) (lf 138551552344142) (lf 9731948684) (lf 9731948684)) (node (lf 1126004373065187498) (lf 8265042170506912530496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 1153002877057400840) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 8265096187314162008080) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9371954907919625748556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 9002839847275296391180) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1130534357749841932) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1107967979624464406) (lf 139104396091627) (lf 139104396091627)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 864780748316999696) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 7896125292435443646508) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510207049) (lf 1130538756333289492) (lf 6510207049) (lf 6510207049)) (node (lf 62129856700463) (lf 9445777883324803252246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112711552868493) (lf 900827140072210486) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 8264961099116549947444) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1130538759554515012) (lf 122609976533143) (lf 122609976533143)) (node (lf 1103514964915290292) (lf 9076770962947600744504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5838725143) (lf 17047249022) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 8855446067257749012544) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 108856349163528) (lf 17114587351) (lf 17114587351)) (lf 141304224686305)) (node (node (lf 319523) (lf 7527082316872943042590) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 131955623329876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 9076689875064563744782) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 918841536971112478) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 6715425586424339398702) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716463577138528272) (lf 1130494776941264932) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1144046262788374702) (lf 1071946878650023972) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96217938911371) (lf 1135014321366990912) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 8265096207105371308084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 1130538761970434152) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372058511608756486326) (lf 8707836089169320017990) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675913) (lf 7527082309176361648144) (lf 1543675913) (lf 1543675913)) (node (lf 17114325151) (lf 1008916274136858696) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1062957271447273480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 1368103) (lf 8265060166213724373022) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 137998641618964) (lf 5973286981) (lf 5973286981)) (node (lf 1621357445551800392) (lf 891794094777827348) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3342673))) (node (node (node (lf 2617434119) (lf 94568939372588) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333678096) (lf 864786791201767470) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974726248130400632852) (lf 1130531060959739942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 9076870032243798425638) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473615) (lf 1080976071694614604) (lf 3288473615) (lf 3288473615)) (node (lf 516139) (lf 963870381587415094) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1062927584632881160) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 9445795942803289505896) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 729097) (lf 9371810759746200797200) (lf 729097) (lf 729097)) (node (lf 1597507) (lf 1144026463994495052) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1108013059601661960) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 15637880999) (lf 9372026940224896368670) (lf 15637880999) (lf 15637880999)) (node (lf 1044953874296258756) (lf 138004682096648) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 738672805482364950) (lf 15772246187) (lf 15772246187)) (lf 3342697))) (node (node (node (lf 13624270987) (lf 1008901984982138926) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 963865983540903982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 140754333728816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 1108015258624950320) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 1810645) (lf 891795194289242120) (lf 1810645) (lf 1810645)) (lf 70927023841393)) (node (node (lf 122606218043535) (lf 9298167898639304491024) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111478853765) (lf 139651667968076) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9076473702282449567758) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 26941055131685) (lf 9297969755648862617644) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 137998239137806) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 8707691947592964833302) (lf 132507057823949) (lf 132507057823949)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 1080953530431176720) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 963864884029276204) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 82466593529878) (lf 6510206993) (lf 6510206993)) (node (lf 110621361578709332567638062) (lf 9445795897723312766998) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7527046280383705464964) (lf 13087719478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 1130533262130511942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 9445840952411284226104) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 131954281152576) (lf 4228243487) (lf 4228243487)) (node (lf 794713) (lf 135247849455624) (lf 794713) (lf 794713)) (lf 1157564759124345056)) (node (node (lf 1466531) (lf 819741998834958366) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 9076870019049658892302) (lf 16577847527) (lf 16577847527)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1130522264732368932) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 7305793448880598712356) (lf 7584211053) (lf 7584211053))) (node (node (lf 783705509597364358) (lf 109962102161480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953558581) (lf 131953475846196) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311374647496) (lf 1108015258624950299) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072827) (lf 9003056051943247773766) (lf 2072827) (lf 2072827))) (node (node (lf 466967) (lf 98965710602256) (lf 466967) (lf 466967)) (node (lf 70922862534705) (lf 116561655005256) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876163) (lf 972886377069330440) (lf 1876163) (lf 1876163)) (lf 3440907)) (node (node (lf 88859811120685952352403462) (lf 963857187447881758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 137998775795720) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 7969822183543728963604) (lf 15638257865) (lf 15638257865)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 1080958479508570156) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 9371810776238875213870) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363561) (lf 1107986671322202160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473613) (lf 1135019267223158860) (lf 3288473613) (lf 3288473613)) (node (lf 1548467) (lf 8855401025763917086774) (lf 1548467) (lf 1548467)) (node (lf 1126021967398977738) (lf 828743699054886920) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 70927023792239) (lf 9076897092324469669996) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12684796045) (lf 9298059812248247402512) (lf 12684796045) (lf 12684796045)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1153051255569743880) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 15570616484) (lf 6715398563727063498796) (lf 15570616484) (lf 15570616484)) (node (lf 5302214667) (lf 1130493675819008012) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478765) (lf 9076545764274534137878) (lf 68726792478765) (lf 68726792478765)) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 1144009973803499566) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973625493) (lf 1135002771931119662) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1130533261190987832) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415221) (lf 1108019656671526960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 1080987068958376032) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1098960780235292680) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 122058542669966) (lf 139647641436176) (lf 122058542669966) (lf 122058542669966)) (node (lf 7822338331541218279556) (lf 1080981565829988430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 747675606690611214) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 1130531059349127182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 9445561710542689075222) (lf 132507057627309) (lf 132507057627309)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 1130494775867523092) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368015970476) (lf 7969885235038023893014) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988683) (lf 963869287243235380) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 8855446057362144362542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1153059505665212472) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 7969885253729721565240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 16107724912) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 1144019866924728384) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 891802890870751240) (lf 6376054815) (lf 6376054815)) (lf 70926084087873)) (node (node (lf 4362330129) (lf 9297933719155262193694) (lf 4362330129) (lf 4362330129)) (node (lf 47834058006599) (lf 1144037459110920270) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1107963581577953294) (lf 7047274567) (lf 7047274567)) (lf 3506491))) (node (node (node (lf 1089541) (lf 1144021517400522768) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 8855446056262632734764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096333) (lf 1130512368188047382) (lf 7584096333) (lf 7584096333)) (node (lf 132507192058031) (lf 747687701318516772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863667727) (lf 105564055650368) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091735) (lf 8855355988668131672116) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 9076689904751377694788) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 94567664025616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 1044936275599491080) (lf 123709958095064) (lf 123709958095064)) (lf 1157563658807279808)) (node (node (lf 12148121765) (lf 864777995108745246) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8707538824106122330132) (lf 15503777959) (lf 15503777959)) (lf 3227975))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 819750794927980590) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 1130538757407031332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202545) (lf 1153012772662280230) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9346855575561) (lf 13423108168) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 1130538762373087342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419772) (lf 9076861052532334362712) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 172041) (lf 8855256889685120040976) (lf 172041) (lf 172041)) (node (lf 141300197728441) (lf 9372026963314640552008) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1107994367903711240) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 15503646887) (lf 8265105202209998159902) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 16844718088) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 1144008874291871788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308920467) (lf 109962840309806) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 138001997414448) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753663541480) (lf 1107994367903711280) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 401425) (lf 1335374) (lf 401425) (lf 401425)) (node (lf 1466539) (lf 131953610063926) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1062930883167813640) (lf 8389369933) (lf 8389369933)) (lf 141304358887615)) (node (node (lf 14765490324) (lf 1080943082922950672) (lf 14765490324) (lf 14765490324)) (node (lf 97926681115943860034904130) (lf 8855446073854818779212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 738667307924226060) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 5167996997) (lf 1130512367516958732) (lf 5167996997) (lf 5167996997)) (node (lf 68726792233005) (lf 1062931982679670806) (lf 68726792233005) (lf 68726792233005)) (lf 3277175)))) (node (node (node (node (lf 1335429) (lf 783715955024183312) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 9298059827641410191404) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510207053) (lf 1130531059751780372) (lf 6510207053) (lf 6510207053)) (node (lf 69826572574823) (lf 9002983967960930648086) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 1135006073083625524) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508519) (lf 138550143057966) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 1130533261996294212) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 8560262128882793775160) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1062940778772611080) (lf 15101321431) (lf 15101321431)) (lf 141304358904033)) (node (node (lf 794641) (lf 8855220868584682405918) (lf 794641) (lf 794641)) (node (lf 98531217821732469624815622) (lf 17046683726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 9002893891570336563214) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 878307491057238046) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 131952938975276) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583899665) (lf 1130537656955863062) (lf 7583899665) (lf 7583899665)) (node (lf 1144046262788374758) (lf 972867685371478052) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87420906365063) (lf 1080969474624847936) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418967) (lf 1008905279020580916) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288969) (lf 1130533264412213352) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280234678) (lf 8707908145663846449220) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851398) (lf 95667175669776) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325175) (lf 9298077857433082495048) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652184) (lf 891820483057057800) (lf 140752589652184) (lf 140752589652184)) (lf 3449251)) (node (node (lf 15369412773) (lf 109961766567966) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 139654083887216) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551800420) (lf 738671705970737172) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 900827139401121836) (lf 4764803079) (lf 4764803079)) (node (lf 62125695672337) (lf 100067235512366) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 1130511269750145062) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969261) (lf 9076770953051996094502) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140973577) (lf 1144024269602144328) (lf 1140973577) (lf 1140973577)) (node (lf 499763) (lf 8265060179407863906358) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 76969035268104) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 9445840970003470270552) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972860937) (lf 8265006115321614434320) (lf 5972860937) (lf 5972860937)) (node (lf 140750441922748) (lf 1008918473160114252) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1108004263508508680) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 8486322024707295297670) (lf 123155906297886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 138003205521416) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 9003074038853966594068) (lf 15906726059) (lf 15906726059)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 900827139535339566) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 138004682096688) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1071984262045827120) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948684) (lf 139651063988302) (lf 9731948684) (lf 9731948684)) (node (lf 4362575925) (lf 109964048269376) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 82466593488904) (lf 1843421) (lf 1843421)) (lf 9445881521099197104318)) (node (node (lf 2080563215) (lf 116557896908816) (lf 2080563215) (lf 2080563215)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8707908114877520871436) (lf 15638241477) (lf 15638241477)) (lf 3326257)) (node (node (lf 15772016811) (lf 7896017206044386557996) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1130537656284774412) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1153003976569258006) (lf 132507057873101) (lf 132507057873101)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 878307490117713936) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 8265060173910305767468) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948873) (lf 1153059503249293332) (lf 7583948873) (lf 7583948873)) (node (lf 61030076637231) (lf 8781713111068560949270) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11610988677) (lf 963870386754863158) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1153059506470518852) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 9076843020541638803512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838921751) (lf 1144052854756982908) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 123158187999296) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 127550328537096) (lf 14967038111) (lf 14967038111)) (lf 141304224686273)) (node (node (lf 1351843) (lf 8264952079822667284510) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 138552693194836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 8560262105793049591822) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 107212987547678) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 7379508373079091216430) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473472877395984) (lf 137999715532836) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1144046262788341934) (lf 1098968476816900132) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911367) (lf 1144019869408149568) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 1153059508886437992) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056315) (lf 9002983994349209714758) (lf 2056315) (lf 2056315))) (node (node (lf 3825393685) (lf 810727102998806544) (lf 3825393685) (lf 3825393685)) (node (lf 9371810785588483047582) (lf 1080973869248528456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 1071964470836232200) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 10847144912193109418018) (lf 8855355976573503766558) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028805) (lf 138005084799003) (lf 7047028805) (lf 7047028805)) (node (lf 1621357445551784008) (lf 1044916484390125588) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 107213927071788) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333661712) (lf 8265006131814288850990) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307530437) (lf 1130533259983028262) (lf 119311307530437) (lf 119311307530437)) (node (lf 8657969201) (lf 9445804913718660546598) (lf 8657969201) (lf 8657969201))) (node (node (lf 1140957193) (lf 1080976073842098252) (lf 1140957193) (lf 1140957193)) (node (lf 417835) (lf 1008906378532208694) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1107963581577674760) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 9445804950002544263272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 729145) (lf 8265042144118633463824) (lf 729145) (lf 729145)) (node (lf 565315) (lf 7896161338824648720460) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1071986461069115400) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 15637880997) (lf 138549069316126) (lf 15637880997) (lf 15637880997)) (node (lf 127557845983430) (lf 138005084798984) (lf 127557845983430) (lf 127557845983430)) (node (lf 9224444023324234301610) (lf 9445471638550141501462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245))) (node (node (node (lf 13624500363) (lf 1080959579020197934) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 1008901980485697582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1153051255569743920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 8855355995265201438784) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 972859988789870600) (lf 16980353229) (lf 16980353229)) (lf 70927023841377)) (node (node (lf 104464276177038) (lf 9371954874934276915216) (lf 104464276177038) (lf 104464276177038)) (node (lf 125907571875973) (lf 1008922871206674510) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 9445408583757311688718) (lf 15906676901) (lf 15906676901)) (lf 3506485)) (node (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1130504671069667342) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 8781478923887937257494) (lf 132507057823917) (lf 132507057823917)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 1080971122617221136) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 11543363628) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583948817) (lf 82471626866710) (lf 7583948817) (lf 7583948817)) (node (lf 110621361578709332299202606) (lf 9076870023447705403414) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 900818886755680308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798700558169410289718) (lf 7969885260326791331908) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 711647911196475408) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 9298239982621621616704) (lf 8523341871) (lf 8523341871)) (node (lf 1056865) (lf 140746078683144) (lf 1056865) (lf 1056865)) (lf 1157564759124345024)) (node (node (lf 1351717) (lf 8264961087021922041886) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 9445804900524521013262) (lf 16040911047) (lf 16040911047)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1130531060825522212) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 8707908128071660404772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783713206245908618) (lf 109964249645128) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655861) (lf 9298239976024551850036) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 1108015258960576620) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 9076843028238220197958) (lf 2089211) (lf 2089211))) (node (node (lf 729111) (lf 7084369458605781860368) (lf 729111) (lf 729111)) (node (lf 8657575993) (lf 117661166649416) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 1044943972181000200) (lf 1876131) (lf 1876131)) (lf 3195149)) (node (node (lf 12282355879) (lf 1080950779504345118) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 137999715434504) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 8707691946493453205524) (lf 16175145189) (lf 16175145189)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1080971124496269356) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 7527172397661583638574) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1153059504457252902) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419347177) (lf 891820483057057840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 139277) (lf 1135019269370642508) (lf 139277) (lf 139277)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 882786895388639240) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)) (node (node (lf 14832279693) (lf 7822338300747308433424) (lf 14832279693) (lf 14832279693)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1153052355081388040) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 15570763942) (lf 7379481350381815316524) (lf 15570763942) (lf 15570763942)) (node (lf 15772262603) (lf 1130494775330652172) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930661) (lf 9445480645749396258838) (lf 68727060930661) (lf 68727060930661)) (lf 3482023))) (node (node (node (lf 9887797105876965343236) (lf 1144021519413788718) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025317) (lf 8265096203806836424750) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 1153055653616320560) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 945853788350218387) (lf 15033720928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1581245) (lf 1008911876090347584) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 1107967979624251400) (lf 6510338135) (lf 6510338135)) (lf 70927023611969)) (node (node (lf 999903581552427150) (lf 7527046288075924013086) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 14362001486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 9076545759876487626766) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)) (node (node (lf 90673421238059478307651620) (lf 8855301941074556616748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 1130534357884059662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 7305793441184017317910) (lf 139104127393965) (lf 139104127393965)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eca823c5490c6541161ac8593208a1fa614690208d3f1a7c3f4875c88eb1194260447188e2132c23a438186b60e02822d011071d410e27a81648ed706e412a87558ed61d52820c32305660b741a4503786b600fc81b503f8502119434a427984f609e4176503d88ee1aba7fdc59906ba0f347fd503b842602f281cc359052e3ff48109011a0221eaa81bc3f706fd40d61fa83ef09b940ce02784788fd31e2c3f447c98fde1f2429a50318c2a2eba36ec6dd175d40be23582810d293eee0ca804d0b223eea816c357005e0db2815c5cb0c6540a632c85950c65409e32c8f50a03f0d6c80f4fa79f4e1e62812c02f2009408e0ca8591052e06ea80fc043203d40860ca85930375407e1e78380a03b085c0dc447986b2163c23c838ea0370cd480cc51902f5405e23f866b0d3d40563e985b2a027002400c857908c20e02808c7c50eb5403e26983faa01b167435a85490c71122e245848709b9402e2d990099f2a1f32803c219037140161ab8565089a0db2801c96912f218444be4f4d80ca3d32800c44f06d918de1ad86369fff0a5c7fb4ffd8b1e11fc1c747398f8a1ce27fbc1951fed1d663ac87418fca1d027fdc48f07353fe600481289fef162402a81ba872b0d741ca439980be0e627fac4e91fe7143c2934ff1891a0e52177c2f305de0bc44fa412f899e132419786ec825704bc00a812a9fdf13a434cc4b70a4d1a4e34c853b0d25182e00d80891df5181e30585390c0d1f7e27687150a551d963ef87649fdb149c288871f0a593fae2c385b29fd307941124fe78afa06ca7f2c45d09b93f8e33786909fbb3f740c0841f1381073e1968331039d3f8619582b29fbf03d40944fdd830227425a7c41f086210ac5a74ef7844a1aec77b47d58f161f527edc0f5021d3f6603680bc9faf01b404e46b381ea01b401246af8d5e150c3594f079e0e13727e2c1071f8927360c0818f13993f560cc8fd38b4a073a7e3c18f1f8d3f460c68181134a104c4d34fcf86b613a427583829f9b063c0c68b168a5f063c47f452d8a5e13242964795900e1e2616c87950f113f2e14d88010efb1fac3be4fc986b615e41c184f508d6059a7e3c181139d3f1627a81669f8706040c7818d13513f060c0818d13593efe28985269f7b01b405d4d6381a6037c0738d6283d3066c0f480249f47013c7d14fbb851e06ea7dcc32506913ede10986329f6b164c7d9c3590719068601681a09f630d6402c838e8e9f1d3c3f1c7db0fc53ebe12e82ec9f5b06642d085529f5718d43994fa981fa121c22341a183260eb402681a10e9b019c3a68fa78fde1cd23b6c7e50ed93e9631a87cc8ed71fb43b547af9f2a1eba7d1c359071a019c3d187ed0e653e8600a801b01753e7e1e283ab17993e760f382328f6f1fac3db4f9b8aa61b0433984dc9f330c4c1a146c785e61b1a7cbc35706d50e2e1ac838a9f2b1fb43d14f9383260682363c6b90d8d3e460a3813b02a6368a7c5c6c11f153e3e1ab855b076e0daa7c6c63303ce0bb27c5c67109b93e262ad83bb0b651a3634686d49f0f05ec19a833101813e1628c83350ddd3e0e278836f07f91a2635f85150d521bb2342c6890d0a154a7c0c2f90bce1b2a7bfc5110d7e1c4c7bec3290ddd2eae37a8ba896372eac58d8b150dea2c625d5cbab174a1be45d14bab8dfa1c0c5d546d789ee1b5a1a9c6bd0daa1b5c33785730aa50d461a982db06a11cae021837c8e53006c00a85170175001e003872b0e513dee2e883e2873b018c1ae84970b460e727bcc3330de13dde2b7837a9eeb160c2da4f738aba06827b8c32f0dd5119e23284ba88b7116c23384dc9edf097415a4f6d8086043a7b5c01b02513da607a812c8de31afc3784f6786b6065c02280249ecb10f426e4f6387963d627b0c1e704111f663f687d89ebf3d6c3e74f5d8afa01141bf479f8f8a1e7a7adc7ef0e993d662cc8f549eaf03dc176475381ea0104141810e8e5b1cb43a9439786ba0e5a7aac35d07313d4e2cf85a704693d361ae8f4c9ea3172c3174f4f8d7e073c2d085a50de13d362d383989e9706640e74f4981f6049a7a3c0f5024d3d162778ee29e87042c08380249e83168c79fc35d07393cf61ae85a707393cee0cc85a7039d3ce617f834e9e6f0c041a74f3589da0c1c799c6bd0dad3cc63f787988ec31fd43b047bd8f8e1ef2797c70916451cbe39787ba8eff1ef43e3877e9e5b13e4795c2ff02d13ca63cf87c50ea13b9627c8ee49e4b13ec79246eb8d7e1baa793c7990fde1f3a792c30d02d13c8e2e586029e431dd43f587f69e3f079c11a4f1d8b2e171278dc5430a9218ba78cc5370a7218ba78bc59d0d593c563fd87f09e270bf41a4423d85720b9c11e4f11813205a2787c19b033a0bb2786c1e7041d3c2e77e83429e1302dc0be4f0781fa05ea3b9c7f50ee53c161af836109b93c0e21d84809e03097477fc1e706060bb277ec7f30f1d3bee0b48165060a043a77cc56d0b8918de2bc83808c6b1fb43aa40c18c6a150431b40bf817e004c0604793900e0d0c398c7310f253bde3708ef590061da63ef87689de70ccc192871e8ecf1ff43b34ef181ea0092777c43d08dd1fce3fa87f28e871ff43a14eed900a1d263e387488ff71ff43fd4eeb85963ba617d83489dcf1fec3fe878c9dcb026c771c30902d13b861ef83fa9dbf3b7c5b7840f17113b7e20d842716a1) (q (ReplayFast.packedGroup 6 0x14cc31d81d31c863be430f8edca04343ac810504f8b1a1f8230fc2712209183e73a8ed90436356c066804922161ccc39b876d209e187431a860f203a43c4729461d9ab6012473a80cd22163b6488687370f0a0e7c1e68ec70c9242aa299c61d0a66187a886c4091db1442e6ad806702b205040a68ec71c3637447fd901f1d820e9c758510980c63d62883c5691f2d44162b381a2a10315a484051038b1600a406d9101880a3e8a87fc25d056d43f6729858d037143ee0aa8ec6a1f3054c6ad4fab9f5606e287bcd5b026a053c70d8ffb1d8d43d66ad81d51ff63a64879c1591d8d43c60328f58a1df04ec70d50ed87960dfa875c3ad1ab543a609d8d5aa1cf19541d585b0a0ef41dc7d950c1a1823e5a872c03103ee3e4a263c7b7098d438e12e832b056d43861928eeaa1bf3d6c3e785b0a1bb1f4c2da5045880e411286dc4d10a4d436602c8593200d435e227907084df09bc74c508f8b2a423a855c0d32155435632a8e748f3300e483881a308921e62201c77b05350ffe1ff84cd0805429631a903b1fce006c85250d38b26016410c84050ff940ee2c980590c6a40ec0dc50938b0e0eac7d987a71f2a1e143e69092a0ff08bc2d08f4a86db03d41b68fdea0af41fc019445f88be415a2e7c2ed040b08142e790c2a1a30c8c1a550cf8caa190471a50cd83de154a793cf270b693e2e7c58fb2a1971ebc7d950c988d60e0a863c5410c0143162e990c380de07c2860cf270b5942fe194834ea17b0c9c1a750bb889212ea85cc3e91f1d42de7c287af086542d62138978a16713ac2924ad5865e0bb24dec9bd02262b52858c4ed0da111461568450a15f0b7c0b442a1854204b2856c59f1e7d3cbe0288f2ea157147421b500b8b0e3ecc2ad900aa1530cd4853c51902f94296145812c9f171ebc21a403380663e2a851c56520e142860dd9011071d427e2318380a12710d42d883e52125427616d82b8a13715bc1bf509989a614aa84bc2ff02cd42561938176a12715541bf5009a01216d2848c25f01fd423e32e85c4a11b134c29345b78f0a1e6a2dac5b70a6216d2845c51302f142262358636a10f14640bf508587c201e2841cc3b09b908f6195823ca1030fac7cb507f9e4e415283ec07107de3dea83dd0550ab600dc3e78f3120e141e62c38fb2a0d30144834505b8b1206e282ac55b0b6141162c386551f6640e63d784369c8319543248e409ffb40447f34f8b87d63e3a3fec7fd1f093e062ba837e9ee719543288e3e9e9f02040124f2fa092164c10b87fc9e231c6c1a84b358a2605f2575c5951ea12a7e575819105862cd454f8f0989de0c140b4475989de0592055c0ab0eb206e23fec7ad0eba06e23fac5a707351fbe7828f8a8fd7155c82d47e980b241123f3c1991e9d1f9602490688fc3013480e47db80b240e21acc3591ff91f2e02c87e88f8f064c7b947c58d723e02346c6bd0d191f063888f2e8f7f13e478841a5832606920d1c19303450d9e1ab836686d30d5c1b4417182b605c20dec19503790e3e1ac838e837306540dc41b7832a06da3dcc3311e111b8e35d86e28dbf1aec36f46c98d721b22365c6b90d951b8635d86e08f171f1c3dc476f8f161dba39dc78b0e751eae3e287aa8cdb1fac33647758fd61dd239ec7f50e791e0e3fe87828ef31ff43bc47b38fb61f9a3c2c7e50f651cfe3f7873e8cdb1f8433645358f9614d2263c7c1098d1e0e3df84c685b31e1416c473d8f060b62035c73d00d541262c98059206f101c7d950338b3e0e52810c053209140062778fbe9feb12c47fa4fe780b240827dac3b120650e661ae8398839f06640e74fa9832e3f9a7d2c3611f513e1602c8fb49ef70d7c7bd46d78d7a1b5a395c35b0e553c4e1928f129efb1afc7be4f7786b63dda33bc6c10ced07c60cd81f08dd31afc37446ed8d7e1bb2377c6bf0ddd0f8e1af83e28367065c0d9437d86b60df21c1c35b0705175e36185d68dab1af436a46d38d7a1b4a368c6bd0da10e6e1ae839a84d30674134444786c2111a36cc6bd0db10dfe1ad837e86f70d6c1bd4f5d8b464152344c32f0d113cee35f8f848f87019479d43bb86b63d721b6c0ad004908461dd836c841b083416f82108f0f131c16c87870f853e262cf8f549e03172c30047ed8aea40da3ddc32b1e011e1e3e387868f47168432d862e8f3309ac087475d8f161d72228c6e50d5d112e7d285b0871b01d405e436d806e3e24793900086d700dc1ac87cf0f9a1fbc3f687990f460dac1b6838f071a1144225850307b6131c3dd8480a0ef40242d850758ab63faa305c4f90c153fc62d18ff0a0030d5c2ad90009e7b018c79e4f8b9f16137407e8446a0e7019479e4fe588d23f92838c35706d941be2ac85b2837706540dd506d818e019a7e9c06103320ac47e95007832a401a835c4c70f771eec3f587c0a0d3162480e506780e21372832c05f1e7d418e2ad85830c8616c2830c5591fd540be3378579205d417e07080668fab1cec3ea85b0a0bb1f5439d505b8c9a16c282cc39f1ea93fee0318ffaa0af116426e505586ba018c24b839a8faf1fbc3eb47558eaa094a3b5c1950ed51f7623084bc8c37186c3ae878b0fb9407e2b7901ea0a71c3c828c5110a55413e19d8254a03f118c80f47818ffa1e0416c504d86521c441a7501d832a4072822c47b2089412e2b585cb0cb21812824c58b0816) (ReplayFast.packedGroup 6 0x802001c15f1ca643dc02180c71d8e407c769858908c6356c6cd80490afa42ac7c5838107ca3b041cf9049080e033c3d38fa3216e1d0400181850151031e0aa8d5a80ff43dc021815f1ca6366c6ad845d1da6162415b90891dba156403f8ec7078e0daa03fc45d1da643dc02182b702be394c2c48d5b1b36031c034846306fa0f9403f875708d101fe6ad80290e7e01fa15bc39f056d1f862a19046856f057c7298d5b1b3611747698589056e1ccc31a84698fc239d222ecd9b1ab6031c01490f702be394c80f8ec708ba3b042c983b120d911762b790f7203e035c2ca804307960e0422e846909a63d641ca8063093911a687b856f00860f2c1c0846921da01ec200501da03a39d287bcdd121ee3b4c87e8e74a20b032c6cd47d58afa1f52880c48f1e7d43f60af8e531ab600ac6cd8049019a41a43ad873921f70f1403350f79ab600ac0af8e531b36012487b8ec10b2639d4066901d0eb61ce41d680668197032c6ad50f38eb60e7c39c806682bf057c76990f903aa3a62878ceb10f3315a43cc50378a2e05f239bc1431d8d057e6ad90371d6200bc06b85a10e6e3b0403290590ab6366c0248e75019a019c39a8f311f2e0f942d58cc107d635c479f8f551ef60f64129848f1c3604d40af8dd0a06f1cdc7608d5b1b3639d40668049206d43a601f837ca06f035c2d0806520b2356c81b8067213f1ce43e990778caa16d281bc0d70b42019482c8d5b004e00b40158e431ba215f432a90771f170f2484f47379ab639d46cd80cd0e6e3b1c81b8eb10caa3e2a81bc5871ab60ecc73a8d9b019a00bc83647379ab639d46cd8049019a0ecc39b85870e663e5481b4f8b9ab601242448e430b0e0ecc87483e5080e3e2a874cd5b2156118c6e8840700563e8a83bcec720ee1cde6ad8067005a056439b8e42a1bb157487250ab8afa01141c14f7b80e23dea83dc14d1ba141de39c90dc8913161c1d9802d0aba1222836c4071f4540560f882ec9eeb174c0f84ed98a9214e434a436ba02a0ade014804920d9080e07a827d021d035e15b8ed31db242ac06b87390fa60dac76c82b71eea3b4a06bd0e91c360dac1018d711db20adc76985831ab6035c023804d009e394c760864120ae3ac487d848f07921fd206bc36b1ab6080c6b8802901ae019a3eac045070112263ea806686d7356c15b83c51da5094e244848309b9080e15b8ed31ab60f1415b8ed304a6390c2ae8ed90b060dac10190158e7240521b5c36b1d82356c025804d1c36394c0aa8ec7091e3cf2101c20320433d8c6ad425384a63ef66e8844f828e356a129c03d032e080c1b58ec106ba3b6415b8ed30b06356c1298d9b00da017c01280f51c36012c77c80670e721f4c7de864120aa16c47588559089e3b727decd5b007a0dac760835d032e094c6cd805f00da009407a8e1b0096080c77c80670e6618d415b8ed3017a084c82d81411ca61cde0e88e9884a700f41018e751ab6012476c82b71da6160c321821b019a019c39b87390eda1f4c12990550b6207cc75885591f520a0c76e451d8442416a101c2b71da63b64320851d040641dc77cc0e31ab5080e28e836b1d82356c0178eb1005a390c0158dd11db210246cd806d00be02f47b3821301ea386c77c8d5b005637440178eb1005a390c1b58ec10afa3b642048d9b00da017c7b380f70a3a02f47de8331056e3b4c32080270b0633042d885591dba11ac141869303660c2c10182ec9df3356c0178eb100020adc76987cd0c6a416c72981430b4e3b1c1e48f548a3b3b641b58ec11ab600bc758802d1c8600ac6e8851d0812366c036805f1ece04ec810451d856e3b4c0138d5b005a390c0178eb1005637442278edd0ab203141b58ec11db2160c32085b10fa21e1421a843707ca0eec1e4851d1d8d113e2be846b05060e0c04a81b286d7356c0278ed9056e3b4c2c18cbd197e3be401f803b1d6237442ad90f10b6241ec227813506d543c615b8ed31db242ae3218e74a0ef198c4b3504f88c61caa7b1c06701c239d277ccd5b009e3b6415b8ed30b06190420287d91df2038c7d985550ab6156401587a71d623b746e8878508d610d41f283829df3356c76c82b71da6160c20280e31f451f662c18641080a41da15bcd5b1cea038415b8ec121d63b6415b8ec11cea1f648698e528fb33b6415b8ec10b16356c0e98e43005a4402299c04321110ade6ad82b70096013470d90f51ca50ade15b90f71ba10ade299805f1ab61f6415b802f1ec63ac23ecc7d91ab50ade73a8ed90a66017c1ae8d5b00ce1cd439987371e6218d43b690071ca6066477c8d7100da00ec15b8025204303d470d4ef99eb20f2c758908103a6390a15bc1111db239d48038e53033214cc02f859906ba01b401d8ef91e96009413181d5056e073c06150078b1a401a77cce751db214cc3248cc10426095419c833b1d323be411690fc9df3057401d806d00be0d74787802501ee0414176822905720b32299ce751db2356c6cd85331d323be431a904f03aa394a77cc5331d3218746ad8e75019a012439980671ab643ac76090f71ba21f663ec8eb1203e0f0c76347d9a1d63b046ad83bd1d8e187e7fd90ee8c3b356c01681d71c8514ce6ad8533005e00ac7588dd10c1f407c87945339ab639d40668ed90436012488587350e663d6c31a8f950fb2413c729859b20423b04886861d0c1e))) (q (q (ReplayFast.packedGroup 6 0x1fec37040ff887e03fa3f4c7150fd1374638a852c9b371844370418b9682062c5774d718a16029c0b84d5b86520bf4386834e99830bf43384cbf81223c9265ec09102c51fa62fd8f328f7b061418487e90f7930be04a820e8fd32d043f2c4ef07b91f2e14086928f7b06044ad47ab97ae04ec617467f8d761a7412d867e8f330c0433845c78662171a3c3c5a307291d7e38c8bac8ebb186437047418d3a2e6a39fcf2104ed1cde08681668cff1e543714671864a0d3a336c3250471187627790968c1f1a7436f446b8a1e11aa2e3c0b316691276389847d86523ce2235c4b10a5111a63de8804889f1a6c36f43e787c613721eec09102d107ae10481eb0c010a96237846d052b010c7c0426f86460b14774415f837e08ca06bc4ef1e55031e2778168804f018c1cb40078ad24392001cd5b21de39d406b8003000e117476082950e6618d406387351eb63cc42278dd101ea016c1ee846904de009c23582a51ab6330424e8d7100da00ec061817521e200ec2b7907d02bd0f762278dd104de001c2b485671d6214cc76e429588d239d4013867084df0a9472181d71d32356c83d80d70006001c22e8ec1054a074c729859303ae3a64013846b1ab609bc75883a720421ccc31a8f951fce1f2c1c7828b1c3611dc149c05b1ed109be15281d71d32183c6ad402781ae000c003845d1d820a946ad8027005a00bc01580290c3a390c7588dd11ae23a640cb81d306b6407c03690eb1ca63b1c3f48e1b042b016c778415f9fca0e02003c2a50e7e001a08cc0f51ecd031e235800301ae084c1178e5300d7164c0dc40079cea356c758802f06ae0a942e1839f08d6035c2ca8003013e32f465f80c71d82057c02e805b1ca6386c0ca85930e6e1cd43998f311eb618d47ca87cb1fce06e47c2838f1d3204641498213042a11f40eb80070c66390c1ee85c70ad21f248409071034619fc336806a82bf3ac40638ec11ab600bc15285c3073e11ac00180d7197a32fc0af8e430ad212746b8806d04de386c39b87350e663cc47ad86351f2a3e5c8388f930346138c17a81f507ce1d0472985931fce3e141c7829504b6140c21d87868e8308bc7c480c101860cbc80c4737873e19c6235905f1ab509be0018d5b08d60e7c758802f02be390c2b4849d1ae201b40638ec101ae09bc6cd84771ca6164c1c787a50f5a3d6c3ae873b1f2606e41208066893b439406c874c84df057c7218eb10ad2031c7608d5b005e0e7c23582a501ca019c39a87331eb618d40d1849d025a0a2c3388fe70076394c6e881d504dd19c66ad802f073e11ac03387351eb63cc43cc8fbc893b356c0178569073e3cc47ad81a320e203d40818dd082bf356c15281d702bd031e6ad802f054a0e7c06b859500060d7402f83cd018e3cfc39a8f311eb6127472181d70e6d12766ad802f1d8e0e7c8028edd054a170c2e0800301ae15a484081a321ae41c46b8826b1ba211240368695007615443388f1b004a145407a849c88d70a946ad804b009a013c70d8e5321ea3b02152cd5b054a390c235804d009e394c76081d10e6f1d0474c446b88d63b0476980d70b3e000c02f90591ab61cdc6e8802b0ebe031a39bcd5b08d63b0439b8d7100523b4c06b859f0006017c82c8ef900ce1d7e39c87d321aa16d239bc2a51c86010406b800300be11741ae81971ab601b401280f51c361d7c75883c90e6d1d7e1528e430082065c1ae800300be01b401280f51c36035c73a8ed30b3e41646ad802f213e1f92235ced31ab6161c1d98f63004e00bc01580291d6237446b8846b1da6161c6ad83b31ec6009c0178eb1005637440148d710f560e3c3e686350ebd1eae6ad8ed30766161c3d587d308d70a94721857d1da641bc76e828308d642ac80ec09b03653e2602e907e9ec73b4c6ad83b320421ce43e98e751ab60ecc83b475f88ee0a947218d5b0ebe3d8c70d8f8903a2057a7c4ce531fce0a2c7b48fbc9ec7356c0a081171d323f9c0e88e528ebf000c02e805b1ca6386c08b8fe6854b000c0cf82a500ba0772152ced3054a3b043af8d711ab6013c1d98e75005a03643a690dc8ebf356c1528ec1009e067c769800301ae01b473a81dd045e02f4062865509110a960cf800301ae167c02f8f3f0ebe35c403681e103ba41fc1178d9b054a030c28b817a818f000c02f80d70b3e3cfc3f28e1b091e031a6cdd07f045e049406147e59ab6012c7b1475f9da6035c2cf800300be41646ad802d033e39d406c90dd03c207743a8907f0e720aa4033804b1c351d06001805f01ae167c79f8d5b02b20504763848f1c350b6618b82250ed20b6239fc3cf018f031c763461f8a221bb2234c00301ae0e7c22e90eb1d81117602f8f8886d700f407942b788a6428a10fc477051642820afc1531d31032e3c0877104ed01fe2c485b28007057c7298d5b1b36012403f80031d6200bc88280670e6618d480e80cb00fe356c6cd804900063ac4017910500ce1cd47ad8f3121ee057c72985310b123e5c76983e503ae390c7c981f31cea43946b8803b0f32006c078809c819743e474c40a985fe0d2203fc0031d62356c1d38ec1077a3b1c1df861f1da5000e87b815f1ca6356c6cd8049197a32fc03f80c71d8e407c76980031c8600b405480cb21f502a62ae802d0b12012439a87331eb618d43e381a30fca416c0dd825b05ea087410f87810ebe) (ReplayFast.packedGroup 6 0x2e4a8d7c073231146b63478288a35704140848024a3530b0457151a789e2460a853d11302f50f861f091888fcf1f9c02e90a6a19b0b9c16f90cca34b02d401251a382f63c1c0964adb95b604544cf48fd84c219da47dc8fb11fa154a8d0c5e3142d467e12f8024a33b0c0c77f8f0f04c2154a8bcc6a722f11cde27c83050e6e1efc0b387b90c16466e0828024a333002479f83d6a32f00fc1ec519582ce46540b450cd9e1e43341765191862646428cac03b0139464e0b4816700763f5a8c8c3111495463e13082eca31b14ec29b86b0a31701843f3518982f605f402d80bca30f00fc1c15185803604b28c1c36f07f5460603981f0a2ff1c0c5d0517d8a320cd4378517b8c5a154a8bcc6a30aa5459627a9164a2ef18a48bac5c30cc545ce19682eca2e31d9486b516f860a1cda8b6c4d707f519ce2f08672a2d70c140b3501d83ce082a14fc03b203902ae1d2829e80a301440554f2981aa3ca2881c58922051f661d587d8a1cf161c873500b874a402a305c00b0c1543d62bc90f49da70c7c769515589fe45528b4c559224d452e2b3914a879715bc1e5513d809e44f2883c0b101e143f628490fc8a3b013428e42a181f60a8236fc50d0dbd183e18d860ea04b00e4883406b80b201aa778c4e51de10d36180834c9fe30ef481242b7806e0ada1eec30907b91cde27a87368a5313b42944f8b80863e2a1acc35d1fe1015e02b8358a2cf0c9c59a43ed8aee0fb2864c57921912cbe1808b2ea1cb13ec87247f580ca1fd27d4c0451f5145960b3816900da3d0a8b1c1c503b91b7e19086de8c1f141430750f586f613e487a51618386189c78f515f8e223df28aec7271e75456e17182db0415456638b8f36a2af144c38d852aa2ab128c781415f8656057a8a9c519066a1bb28a8c17d0cfd3f5602e8fd4a10f13e40b443f3866a421a1f6c03d040e06ca169c3ed07e6137214fc5870ab63fac01787cf0f9a3cc47ca9071094a44aa14ec29f05a60a720e7c1cf02f5416e026905aa193010c864514f822a045c4d1514d891a1aba8a5c273034545261358692889700247aa41b9889606e28a3c05b01851ff602c87fc9f6f164c02c86351f6e06e28a2c0390ad23e4a7d1c4051f451ff62c987fca287195424451418ab63e5a3f1c7e30d0505be069840902dd44fe2ce8632a27b0e9c7d943cb8796423a89dc56900721d363a68f92a0af0edc82b40ab8442163420480aaa273002406151378b6e3e5a881c5570b61411602e80c29e530eac822491f875a440a3aac2190eaa401a0b7c16f123d001e01c85691e52001a89ac33d114544ce22688f29e533ca47cb50298b9640a221ac649080a10d2898c02920bd3e8e2c58fa2a25f1654317512d8a921822244c04f091144ae027838ea253172c7d643d591920d6c1ae83d4a24f16142d95125832e06640ee51238a821822890c04b00cd447e1cf85b4a23b3e5c7d38066a237013480350df8b860f4a346d0df0f8d13ce27983070d1917be2f785f50aa544662ba857308d9445e36185d109b94456792803b20f9444e08f8123004944461ad835f07f5443e2f985ed0aa54436343868b0aa543f60f280a521f904961968517024a05ea885c5430a6e1a52882c3d907a2166479f50fd848243e618f86191ded43de196812102ed43d62bc8533070243c604c816aa1df0e841dc8d22935f14dc2a086090cc519fe4d781830cfd43b623183fca1d717341f150e5861a1b5233fc67f15dd412619090488f8b13ec3e2507d89f641f286bc2f1047e435a11dc5490d2d08de11d82e3046d435e0f28200a1ab17e41fd50a38e1e42263149088a143113459e509f8ae206ca844c3330ddd42060498f24a0ff13b4288870b0a5541f61868166a0b3024c0b24b2f89da2cba790c3011e653b761808719069d1fde28683210d3a4162112c1e5014e08923dbc7b70fed2576190850d0dc10d36194870d06991ef628a8f7c8cff26bc3de867f05fe06040c28b4112b6283427780d70f1612740b3895d165a2d2c7908b4905f2139c37a86cb0fe21fec76e8b38965f1c64799495d89de0bfc2f185e512ba1c64597467389ce1b2a13ac673088d07d60fa8274a0f70bec1a6505982361b8c824ceed02e119fe3de89af20920bfc27781670cfe3c8638c8f210da919fe33f8b42a0a31c4c828467f85fe13bc0b3871b0ce20d3c29690530a560c3c19184fd0a1e12f40868b4b141a056c5a48a6715922ce459f8aa105f2079430c867ea09306145a0495d8bb2178c2f28f3312ba024c597446b89d211aa823c1bf046940862bd85770db11e2e0498f2c8eef01ec81044c584ee1dc43bb87810f16131422a502183ca090c10047c5861a3cca3bac4e70f890b5e17882d70f1e0d0c16a82d30ec7080413b87750ec50b5e3b0877305ad3ef6340873e9ec7143c29542d784020b5c13b4f218a5614b42878f1b88ca12f277ec5110de11ede3db84548397072c7f045f18bee17c42a94ef9862a1b7a6cdc5091b353bc617b86810d911ef63de89ae890311a42404ee985920d223f4c30b0fd102362758526810702340414edd8a160c846cd4ed38c261b82041c08300493b1e0d381d88803134c2004ec18aea0e02758c1c505653a661a18efd0d9539d604a80f29ca71c3c29645298a221c2c294473f85ee1cfc36447e989da1fa2721c4ef02cd1f9618487e49c37)) (q (ReplayFast.packedGroup 6 0x156c2ac8c92a26f0fa42b0913708714a5e1809296837301640dc52af8af23bba0e7c2a9039d0e962ad83a51fd54ab617f8162a55716542d081dc900b0e841f485611f6600047cb41b98b1206e23a4c6190e922012316c6bf0c594aa60bd867ea54f144c193817aa54b19243aa52a381260ffa950c02d00cd4a7e02680669f63164c7d8529d9a4a04fc678529b8b8e18ca94cc2ff248d403e275900f0a49429e19390a6a52f1c6436a4eef89d212c4777529584b60b52949c24d06854a4618087170dad4a3e2cc83948f2b1aec0f287951da51ede77886810f6d49561908170a33b1bfc8ce4f2980a63ca28a5c31924a91d7618f875c888b00d48a5426784ce1112852c05b21490db602d836ca50b123c942444f8ff6113a946c31506260c44528528b9a620edc6a446c985f21b22944c5790705034e07180d319ad4a1e0308fdea50b018c1cd52838b4e154a940c03f06fd461e1fb9186a4ff34841d28d229d0b3a141d38e88a4fb123c25f527b89ae13342375279860e1b6293bc01b001a0272937c19724dd49d627d86d8a4e701cc1765271a356059a936c21924d949be0cd820aa4db16343b5526ba3a20df2934c56f0701499e18391e8a3eb0a048fa526585961c82931c307221a1b628e8c305021200fc0b14ccf81c6037c0738cce84c313dc1fd425f84be0982896c53b22590986174826123a1498627c83faa4b3065c92c480f848a2054435824110910916122880f047e202a122c24b048a211a047c08f0049497e29f854d0c11448e29b9122a4bb002c00480b8a4b745f419a8f5d02f549660cc81d8a33f0cbc378518f8aea0dea8c3c575230d2b5635f825d15a912be92c8b12895712ac2578b3ca1a7016c02e91dea10f0c14787919f05d93a462a185370d1d39661d690d29083024c8434835860a15248c0918e905320d441487751081392672c8e4904323a4292cc4a3161946b67e081850322246a142c2852359129e25384ab172146160099184a4af13d41ee52558a0e046c0b852538a9e14f434a52519da63c54339524f9e2a1b2a926c25b23412b6e23f8dd4938f271c56d524b865241ea924c57b0d2111c61bf8470a48f13d40b446978af61a5a922c57703650abe15782eca383490c8f941a9835247028dec3350d7e0c3478791bca4830ab416642af855e4902921c01b002a02e2920c0fb0cea09a277ad2411f991e4e3c9860e84473bd4111524196d63f1a83dc2cb20f5429e28b90a68dc70c6c371523f80f63c9291ec2211c8d48ee17986caa4730fa4595522b888213727cdc5a31f350f8626983e0a41f0c641908ae4a343079417a873ca2ff096c15f917e9e47002c00d810e84db41f488a810e83ff1d8439e826d03fd2e8e79185cb24552dae17f90bc944f289c5b58a2b0bca2e8a513ca270bc24682513d20f144d48de18582eca46b06ac10651d78b7e475a919c01d002e02e2918c01b002a02f214dc2bf05350af658b82bd15c548be13282b4a45b06fc90dc32b1e3d11162228676a39f486c5714ee98d82099c176473f8d021394081873e974b0c8c77446e38a0a1b8a33ec67d0f912a1e5438ba515152a1e8e78a870c2229da8e7c613239d48ae29b863085ab045c16a5229864e489e17e834e857b0af455c52258b8619a2911c3251dd146fe19791bea4430c8c164834aa39b16642a94ba5a39a2e927bac32722b108ae1158f74a43f0b241a84fcb846a0b7c1a442d586361a747e5860e844f1c448db4223844e0b54111456d8ada1a4290ecae31752486e34e8b98a2f70c546cd462b8c5645ea8e5d2152396027290cc5c303c1048609083f2a42f194c68b52158026002404e52138d5e3a72908c39f204946a68d48b169f730bec7dc520f8bce2d9a906c39107ad482e0f680892109271e08b8113138d48262a485410d61072e09081caa40f15cc301520580c208da901c19b033208d2371c69d0dc53f861148fe0a403048408e8024a31f1b048c7474f8e9e2c5a7b2c4f11ec947fe17d904ca3d747ac8724f7580e63dd28fed1fd174d46f627d87c5237a172c79d50f189f20c1487851fd97521be458b51fb888613728fcc305237704248dd519ba2de0c1427c87bf0c16466c8b551f78a0a1a7430784a50876045c2404285850a15ec1444eb1865a3ac28b9c25d22e5201640286e2a3eb13dc2fc86d8a3e7016c09351f187d240928f7c32702f947b62d186ac8cc315cc2b68660a3ab16548ea51eb850241f28f4c4fb20fa0a0436c51e78b72198a8dec6bd22a63cec28c859d237947962a2854b0c5d478e2d0863083b7076c32f8350a3c31a7408b8cfea3bf097415951dd82f6016c0be51db8606042404b8162a3b31fc43fd860e9fb33f640bb51d78b76154a8eac5970de1474e2cb86aca3a3111c26e51cf8c322e0a8e6c615170d472e006812ca3930c9c77551c7873e16ca8e2ceed12b93ac60908eb08c5b0ccc31651c38a0a3b4a8e0c09704113c0e2528f02a2ff044c14d44ad968212b45c9429d822e1a7414e4123824605e23a7d17f174d1a0e3a786828fcf146419a87e6a37f1aa437845ad873e16b28cec6fd174118b6316862b233946f67828352a37706b414246d78bf21b5a3aec5090eb946e60ce919ea36f18a479d4401899210028dac03d1fad3bfe12f8efea34b02dc8d250f1821243c28d9c17d00da46228d8cb99094a) (ReplayFast.packedGroup 6 0x1342c481950d86136c26a84cf032e095c7d481f304fe019c002802900562f8460483ed18da155c2e487d90bd61f2463383e51f364324639866b18e109fe06280db17c20fb40368c6d0aae1f64633805f0179095e13e8c090056038c0334119809a087c2c4828f03ae401c08c865501ca095c13f827d198a304c2ac802b052716c482e929e84af0134803906917fe15f41ad858903760a2c36184db09aa133c35f81970526331c7cd8c9f074644c45f683ed1972440c3e68f951f62045c616805b04ad0e8e3998f95207a3ec2149c04d200e41a45ff92b90d821af434d8fff0b5230b402f825717da44c439c87d322d20ec212bc04d07da01b465c8f67220603d43e98c130e7200ac0334119843e41a495c905b0426162402681bb051e1b0435e859d0232191c898829304ae0e8c8b486b30fb60fb49248bee8fb71b0435e924919751ace2be86c30d7a09fc0d38cbb17de0fdc3044257843e0a3c2c4804d037641a495c859d0232416c109864705260a2c35f87cd0fa23e543b68fb10d3a030412b81a7059628cc11f8b2484af0a3c7d481f30c76039412b833905990a4e0269131051630045f8865501ca019c0158c1504fa0fb400191030f9a3e547d88477022e0a4c61846478d7e1ce43e992b482334ae42ce859f20d21b0435e8bfb19463ffc0728c2702321ce43e99169194218fe13f92488233016c026913100ce2f9c015806d023230321d8d24919890e8e3269102856700bc1d1421f85660a3c0eb8bd118aa013463580e5043e32c480386490eb61d5439c81f300ce00bc0158c8d181e09f47d4421f851e075c5e882b318aa18fc10f805f0b3e117479f92b907b2123c09d8c28843f075c6358c9b07624ae410f864719690ec60eb8c9b0b2631ac5e880e5009a065c2a2859d196a1f6c6148647008a1acc94f87330c6a3e547d881bb08ee016c1458f6907611ace02d802900562fa43598c0e8c8f326c2c98bd101ca013435f8c8d07a600bc94f8733169618d47ca81bb0d3a3ec231fcc5518d61b0c17582e50d7e08cc5fe86391e5e16ae2cf8c9a85670a3c0eb8bd105660ee464642b3851e075c5e882b3075a326a159c28f03ae31545e882b31f5209f41d8c147181d0e8e070929e856707cc95c804d18d6167c65882b317d2081c657834b8c7e03943aa42b3a572167c65881f3009a31ac06c92a48523326c033839f25660ec40a687d50566329a147c1df0b56191c17082e505d20a3c2dd85970b7a165415a829125a20d2c56482c115dd0a4617482e5056a065c2b886dd075a2264651428f832e15c436e85ab0c8e0a4436186c105ca0ba495c8553051e3224628802f10f20e8c57082b525a6328a570c6c10d7e2b8243ccc670d821afc43c86ab0922056464c4c238a1a4122460c34b226a329243ccc51009a328c7dd875b074f1ce482f428f851e0e9c460887905d20b9415a92d320d61afc48a86bd1222241c37a92d118bd21e617582e50d7e31cc62e88c90b86308c11a8cc704321ff443f861110f1230614783a70d821afc35586ad08ee124414588c102b2314a460cffd1f610a3e36086bf189e164c1478c950d561ab423b849105160e8c7f3901122550a3e1478c4e8b5716ac3238291032e2f442b88c4d25722302626cbc1178e0bac17282e90b2e165415a8bd9046a4b1c5ea48c18dba2f345e086c30d821afc2a988c117b2087c1d18ae189221aaa10fc59300b21b0435f86ab043e1ab2460cbc1051f0b94174869b051e0ad444e46dd8d861b041ae91cc8c8f230463b92b90d7e16ac63d85bb0b2e16546318c8518fe4b4464386470db923060ef8bc9118231e41d38c4d05d60b9435f81970ae2318c57085bb0b7a165411a8c7f04321ff48e9ca6b0c222992570cc63189a1b0c17586c105ca1afc2a991d3046a31fc10c8ae10ff9474e611906b8b862322611c6bf23c92b8643f886f0c22170c48348c18d861b040cb835d0b5631ec2b891cc8b5716ac0ef48939932322c655859f25710cf6271906a8567118c607429185d20b9415982eb09aa13640ef91d3067a16ec2ca8599046a127c1488c8518ba31cc6188cc7051a4b12148c2e505d20acc449829111330bac172823518ce31449638c9e85230bac17282350d7e226460d8c59052211fc5278ae10c262b7244cc28f113230b4527821918412266147847f15bd224e17582e5046a0ba41598c63189a308c63c8c7f052e11fc96643bd992e0e9c5ed433d832e0ba417282b303be15c48e986c30d824ae42a981df06ba0ba417282b3067a0ef4449889917b2328c1d38c949133227414782971845224e5e08c51074e313a19ec35d05d20b9415982e1073e170c46092d10696226462f8c4b1836317419e82911125226644c92d3851e227244ccc7318623334146865711314b4617082e50d7a1afc967c3490e3d23066268c2318f21f6c64243bd89aa13641ae849f05d20b9415986bf112a2304467869d190a31741468c3087470e8c5e78c99074e322a1d1c3a317960ec464443a387460ef45e651d38d821afc8e952cd84322922965c57d1f154b262478026a58f0a3c962c219149d4b0e2cf8638a583190463752bf8c82319c2cf8c6ea57b14dc35552bb8b3a18e295cc6c30d82065c1ad857d0aa51fae3f5906f19754ade32a9054a56b16d431d80c08ffb08643fe52b3993632341d38bd0a563)))) (q (q (ReplayFast.packedGroup 6 0x116015800503a61b0c26d86c1099e065c5e88bc7179a0d742d392b90aa62f2c2aa85770af606ac0d78bd317ae19342da87cf0fae3cc41fd83e906ce01142f486811551011635e8b730d0217744f6402b8056011c5e5800503a600ac5e8855b008a161c5e3865521ce415c3e787cd17723cc47ca80cd17aa036440280ab0aee2f4a06cc5a10d861afc2038639045e2eea055c5870d861af483c880500022f4c0559140819b00140e9802b17a2156c5e390e70f9a3e543e78f310caa161c82b8bb9008a1b0c35e84050fb220140008bd304ae4502055c2070199011e022800503a600ac5e88587178e07445e486c30d820b8417286bf06b615f495c86551f5a071c2d28bd517b216d43e68f95080a0e2c1a4833b15861a745834045800a074c0158bd1070a3e7a015c3ad000a074c0238c6b03a231ec02783850d861b04022835b0afa3eb465880ab0f4e1eb43c2873b01b200ac60781a702b2329a0d3c463215603941f284348157011c00281d3008a4ae436186c106b615f47d68cb10b02013c0554045800a074c023804f070a3234017804501b300140e98c6b03a231ec0708290808b013c3998f95008a32d42c78fb301b2101465840d98d861afc2d08639045e101c5fe40458d861b0435f85a5008a1ab423b81bf2256162c31c8cb0819b0f94304404782a6001402386c30d8215f41ad8fad0766161c02781d118c631fc32185b50f9a3e54055c4051f65011e1d98587009e00140e880470156318c63b8c81042206b40d392b7005e1f3c3e98f310e72450403383e5018a03640668be31fae2fda055c0470766161c02786b7040600bc055827f176e053410f428f8922011213fc211050602ac01783b30b0e013c35b814d176a087e1d2900b0f9e1f347988f950746450489584e3087611541ed8503098d084636086bd2491080e0238c9302b205340a08c8b18163094232875282331b0435f85a505621ad2023c00503a2011c0a98c76808f00140e883b3009e00bc83087d30e72019c0a980e118c5011636086bf0b4a1aaa002c28f043e00146258bc1008a313c1df804718a241d43e78f31000a087c5e08045189e0efc147811918b60adc60380410746112413e810f01ea04ec60d41958082080a023c3bf005e011c629811918b601fc62e91690f9e1f4c798873907460adc2248c07008209f408780f501ca448460d407f8d821afc03f404786ba0efc36184db09aa133c0cb804718ba3e6c2bb857b18ae316c3268f271fe1011e1df855b005e1b0435e8585224e08443e78c071e6209f41d1900508921a5c62d4045800a2f041478c4b043e011462884d506b6065c2be84cf0d86136c7cd8c5d078a03940aa8c5302320f249658c5b180e45a401587d30e7204d40338c1b008e0652022d2b9008a00145e0828f1896087c0eb8385009e0ecc13f8c5307ae19540729093080a31642ce8c5d20123ed213fc11918b615641d9804f257201143ec90e701ca31643e687d30b3a3e5439c8c5d00ae019c60d802b180e09f42318fda836f0fb40794195891e0e5a002c21f0b1200141478bc704fe1f3431a81b705163e543e7811917ae15641598bcf075e2f341e08bd705160f1c5ec866b06ba2f3c79881950d861b0426786bd09b2065c1d892b90aa62f2c236857706ae11345e987c9172e176c1b343b185160f1c5ec8bc705d60b942cf823517aa0ec410c839114cd0f1e36086bf23d90ebe35f8059075e11e47d8903d17b10ace10f8005051e16245e3827f0f9a18d48348bbb036e3e541598bd91ffe2ef41e38bcd00b2147423b8f9f071d147602d828b05c2133c7b48166878f016c24790ad07632f1c17582e50d7e08d45ea821915221a7454141b7836e3f9c1098219179a0ec45ea42b385660a2c1568ff717790ace36086bf229a3c5c5e690d917a909fe002828f178e087c2c486550b5e156408c8bd680ff168c24686aa800b087c03f83b3000a18d43e6828f023209fc8308c7084ff087c00286350f9a01fc1d99077043d01fe00286350f9a1d5c798821f0b120a3c36086bd04fe01fc31f92b90566156463883c520ed01fe08c807f18ca31a47f88c7080ff4ac42c4807f0b5e0f1c1df864311250e8e2ad83bf205909fe00286350f9a1d6c39c821f0b120a3c08c827f25720acc02685570ab231c46508cbb078a44c41e487ed17dd0ace1e285b10caa4afa13fc28f0232001431a87cd0eb61ce43ab8f31043e4ac41e285890b6209fc32a8c6484ff16242d8804d005e4504215806684af0f942bb81bb840e1822002c21f078a0a3c36086bd0c7e0a3c10f800504ae09fc3e9873905660134147821f000a095c3e9873922621f347ca900720d216240dd828b20b6084c6488bf917ca01b41d18fff184a016c1d88c891f6240ec23b80c51ed2019c0158c0a87631b0c35f92c28747324436186bf2576325213fd2b100fd095e2c48c650ab6046463885b30ab61f3c798902d056e1124604804104fa043c07a813b1841046636086bd0c7d001610f828f0d86136c36084d5099e1af40cb835b0afa0464002827f1f3631cc8b4825684ff001436086bd18ce418412bc63f18e1001695c8589009a06ec14587cd1f2a0014637859f0b3a319c63990791ffe308412b840717e9095e7ca8fb108ee016c7b481471811001682d82130a3a2fd432087d30e721f3c3eb857d06b6) (q (ReplayFast.packedGroup 6 0xd6c1308428813724042a5853d100a180c04d8600900b0d7c1ad926108511d2e18090be8b6716cc48588650bca237a2becfb70e9615f23f5c18f10451f8e872846520f918be31789108fb70014105409b86be0d6c27c809b07f91f5e194870d1e6d05360a68da48f9302cc85446478f4a191c20d843110311e960c888b30f3f0bfc826479d91da1074412475b865e14640bd9153055a0d42263c8a9083a205a065c71721ca19e43e285fb061a14f42a7907d069604048ac835116d641341878323057647ac81f84c708f2213c43788cf112a220c41882f503ca1aec12d815b01951d4e29e854f0d2245bc3474453908232fc229474d812203ba35bc30b0bf61b4a31fc4f70c7d0a1e1438e851a4d1ace1af835b09f2024c1fe469b997e4204302467b8046006414582c10d3a045c0968dfa8c2f1c5c2eec5fb1e4114d6165835088a718143e2416b861a05aa1dfcd1307d234621b0c2c521a10d5627c9058850f49fc1d983bf1d0509c63928ef4837b0bdc7858ef0834b1af427d8f0480573c141b0802b0892069429584ba834b11dc170800505d200ac224802300220d6c64b8453182e043c143869b06c215941ae8ca50d7a0ef41cf84b51202244433d81bd199a163c0d287a522562f6a0d2c35b192e0014624803903261af42a5853d06aa3cc47ad87c9204a06942ee83e503e6182466141bd8d7e15142a786ad058a015e0c888b280570d84479835b192e001462485650d7e15142a7805704d60ef41cf84b305261aac3ce802b1999015e44680051892064c1ad8c970aca0d7465286bf0a9615141aa80230032153c1388c87077a0e7c25982930d561e5c3cf8ccd0c6a3e542c7866b00ae14d4619812d05520a2c62f8059037a3e1410986170c7233221dec8c906ba32941ad83bc8d3700146248023002209ac139810f182d0d861ad8c9706c211b48998cac8d2f0d7c1b08ccb09b9191e40f841d11c9190e48a86f9122118fe1af835b21a90f562778fbf107e14b41ea871b030622ca317c70311650f561ea85450a7a0d741ad83d10b8915ee27686bd06be0d842bd461b8302063441740dd9a32037466845eb89de0eba2f4c54b0a7a14742edcee50c0516d642280a110fd16ce2d988d70bce217a2d9c5e10bc6214a1eac4c707a916be19390368b530c947ce4503880a1724281457d83f245122bdc51309b9140e2c585028aef22ac0c188388ab30bf482644c7898e0d741ad85591a620e8469e455986ba0d6c1d683b91d3d14c6198817c8a3b13ac888450380b2086430d9006898f0f0c1ae835b076a0ea4697447986ba0d6c86f44758a4614847824455866a1c4483d44298852234c21388e48853103c20d88d6878f236c20788e88763202420e8836875f1afc2888f04874b14dc2a086048747012406790fa8717013c016874c86af15742d8434b85fe19c219dc2f90bc6138436542b785fe4592003c3eb000d0ace213841b16510ac62748526852700e4838429189da4a5a147cc9d080a32e213fc42916dd095e2c480e50caa0a4a10fc5e10bc6286a108c6c30b2a1afc31742078d861af432c860080a7014c2039078840711b40e3d0a1196506ee36086bf0b4a0aac35641af835e185430c8b46835f2cec3098b36835b0eb41d08bca83572f341dc8c88834f2f3464f8c67193a0466026834a815746b47e0894f03062482023c40701aa24a2022c6490432101453c402b8cd61f8a002c005008a0e7c7a68045005600140e98bcd078a326a022c045005600140e88197008e15ec0668c79023202ac6444119832e0014023857b019a00ac08c8c9d03a6326c6338655008a03940e88c790d861af41b183d3034e0f941f58609040e2f9a0d3c55b005e3e5c3cd87850872146c0ac814d193211d46064119800a074c0158197008e15ec0668c9b18ce195436184db0d82133c2ec811907f60f4c64483e911762cac7d6866282330114002802b032e011c2bd80cd03a231e4055c141184e05640a68c99181a11843a94047808a00140e881d3032e011c05581190b4e033495c8555035606b432585b10f9e3cc40d38c77028230920d6cc6b191a30a4072802f07d2012c88e41ab80ca169c88085a700ca0f647aa4119808a00ac00281d10231069e01790b881570114015800503a2065c055857d019a04660a98c78815702ac0238045000a074408c8577036206bc63e8c8f18da32ec3f587cf1e620e8c15b8141089230447ed8c2a823302ac02380450056001436186bd032e03346338ca119121954837802f20ae1f3c5f38f311f1e0f940dd8c9c819b1b0c360835d250502ae015800503a61b0c3608197193632bc1ae85a70199011e022802b000a07440e986c30d82065c2c092b9008e02ac64d8caf06ba03362bb8552815700140e981d1005601142c092b9032e011c06680ab0d861b0417082e50b0a160c08c81a70aee154c1ae8c7907a6327c462865b1181069e63e8003197616d43e78f311fe20504654828f1855046601586c309b6135426781970231033601586c309b613542678197019a19542c2811998ce31cc636835d0aee3e6a066c02b000a074c3608c6b193632bc324835d0aee44a46584047808e19443258c6a808f011c055cc77191a32242c28c950282309424b8118808f1604298802f07d23e5c79887cf0b6a31ec64d806502b2050465391011851) (ReplayFast.packedGroup 6 0x32941d38cb70d861b041ea8cc90b2a31d421088c70aa510862ca800518921b0c2b7856b0b7e325c2be8cc287ab004430681b5074e32dc1038ca50d860bac36082e50d7e31d411a82190ffa21b4535861123ae29921d9c0391e623d6c149868103450e9e5ed8207194a31d41d98005189215747f583b3000a3124027802d074e1f4a103c421195a081c1ea8cb71ff6407c6198c17026a2f6a1eac3d5078a2f6a1eac4d505ca4aa42108cad040e0f54666800518924a1424785370fba3e2c6658c1722d23d7c222420797b611d40028c49192e15a401c8421195a31d40728479196e3fec619804b00ce44ec39a81f91e62330c7cb83e5077a166436186bd0ad617140ea82070c1218ec62f8cc903e61d5223ccbdb18ea039423a80051892325c2b48039084232b41ea8ccd0b0a095c32a905518be1f4c3fa8739091e019c0258c3288eb325c1dc8bda884305545ed43d597b63d74619807f028632b21decbdb02a6321a1d7c0f91e0e0b6c0b3435d80224454889435b887a12c4236408f8d7a1afc38f408580220214047428f8022022c7a741a59f2233740998cf08197348c1d58d26803312bc00c4057801a3fe2023cb750dfe2be2015c66f245d006658484a5161d0046008882300320634459401f8a2e0ec2008c0571192007c48083d500ae004435e8475034900460088019005618bc483402b8022015c29e801f1202032c1ea854f008e12f4347850f0055032e1ea80190a4619ea015c4ef0055011e00f890100ae004400c84e9075e1c7c02385130c36105c359840d11ad011e27483bd1e0900460088901003f015c35984208023015c023871507aa1f943598475003e152c29e860900220d7445f80cb051d007e1ae835b003d011e00883d500ae152c29e84ef0fca1acc295850f097a1f8c02341a587aa13b4295850f20fa3c6c872405788f2015c31f83d50032148c29081a50cf70ebc38f463f8c7e191e277852a8c7f0064289863f1165190e26784d50a55186e00c88a9030620da02bc01900ae24022fec5190a3917ae2649188889b0c8c22645e9858a3dba2edc5011da516d66c4923d1cf516ce1928f1e8a8b0244104451d8e1a3df2226c2c521fd107615082ec88170c7c3ca426186521baa00cc26100321fac48042618f1609821e3cf312049098600c83c7120106b638e834e8357001461e8c39089a3112065c8bb109e179c46540198022152c29e835d07aa006438d87190a46148406586030a3a16cc7828c9d19721014472864918d9032e17e83d50032148429187190e36152c29e80cb1dca1802065cf0501370bac3ed401989de0062011c3ab078a34ba00fc1ad035500662a5853d05fe059c0118019003e176c300401f87aa14f42a78291207e0d4200cc2ff0ce2026c59780cb00460064472881f0bd2104c46b4019803e006405e916700223dfc130882710fe23bc2da86150a89098600c801f017a459c130840b0a8a107440880a310551516008864f1b3d107605380a51011102e130801f003202f400888ed10e6206441b86f50142367a130c6130c2221ca065c0230f161f942a5853d0c0a2cbc2d9809b80223dfc2a2854f1e720b941918f050a1e1ad404d8002804700442a5853d0196008c3f286b3008f1824332402380463c14289850f06960bfc0088f7f0a8a0d7400c854f06b6199c1a783230d563d2c2e1809b008e3a9c6a383b90cfd011e00c801f018600441308e791caa367410b804684c3006400f80c304c2361c66b8e591afd0986205883710e6028440c409b913a245434e88f680470bfc172834e8023152c2a2809b04c224042f580110e361072008c261120213bc30d80110de614aa008c261120217ac2fe88b909de186c782800505d60b84011809b0c1a190c32d801104161474417884b114a257478a87748c8717f4130890109de186c78280230d8a0f5429e835d0a9e0d6c0158c97194a0e8432188a28bfb098448084ef0c363c1401186c50c7e191c37c80110ea600aa008c261120213bc17081690bd617f400282eb0136004400f865b0416147404e464784c2240431f85eb0bfa06344134643896e1a3a31fc183107d186e13089010bd6144c01186c50c7e22cc27e860d0306186c42287f1062a386a30dc2611202144c01186c50306186c40487e50d6620a22bdc4e50876040c3db4023804624422bbc32d02f5008e130890109de17ac1ea809b0a96151429e80230032153c2bd81a5061a1c5428781670daa18e409486ab207e119492990e3116615142a786ab0aee060c422867b105900ae01586968c7f18fc32188b88c7f1be445945fd84c224042a585450b8e18e2263c0c301e1108626388d3084222fa263c40f082a22ea130c261078d0d8617d8360883b0d2c31c435f8ab600e4860426186be0d6c1309260876302cc29842618d66098404d863f07621bdc3ce43b181361e94263426184c2026c2fe85d90c7e1e9435984c70f3a0ec43ff87f309c21b2c17c880d083a215a1d8c60d12ba0ec2214d24f12b90986359809b0cb618fc3d28b6b04c210a448c8705117110a637f86f71169098604d863f0bb217f432d8b6b08521e7427082610d9510a604d865b16d61e943f887fb0852131e413841d11dd10a630685010dc20c54263426185e60be4425409ba3ca17ac8f2854b0a7a240404d82610d36191a130c90106be))) (q (q (ReplayFast.packedGroup 6 0xe600880050d861b0492c85530b36076201bc56b0cbe180a003c001000a0782000c001008a069a000c001008a00dc26a82e518d6001c8a883c5178d001e26a82e508ba3e2400382a9255100de0008045006e4b046354037808a000401b8c6f0072319c2028b388073001461b819318de31ac2c1855d006e066435e80cd06ae2f1c3e78f5b007200b40d18c650af215d46388c6d0cc617245a288c30cf900e60028c3706ae1f3c2ae86bd007243041f48c6d0ae6068463840379e9a001e63583ab18cd00060038037008a081c002809b00fe04640008f73187e31045df8c3b078a282c2ab90e70cc61f340ee8f9500a606ac5f94001800a06ec7cf855d03ba41dc3e787cd1eb63e543e38001005a2f343ec907901b22f520ddccaf17a2326c0728563075a0e2a08cc07f006e1b0c35e85750fda180c304865b02322f445f48c9b123e32c208cc011023218ec00286c10d7e3e7c4268a11140a17bc0ee858103860d5c4ef87cf0c323d6c86e8bec823300140dd407f806e001436186bd00fe15d43f686030c76196c08c81bb977e30ec5ee891f188504660fb8be917722f9c072848880ff001408c80e500fe31046579143193901fe08c80e500fe00fc00281f90ca230fc61d8557009e1f6484983bd080e2fcc0ee81ab8d861afc2d0822f0c7104660028bbf03f22f4a04dc0451e9a069a03fc005013601fc620409b83f207dc5f54037800a0bac17082090fda026a003c045000a001c61f8c8d0ad200dc0f98bd10772039489d838b009a326c7a68c54806f01140038c8d006e0ee45e84037808a001c6468005187e15a401c8037040e1b0c36084cf0d7a136408c8ca7035618241f290250f421cb40d1826b0d22080a0d5c045194e133c26c85732232071a08cc6c30d7a1afc08c863b0c92180c78c8cb082330b9426a92a90cfe039c0028c3f00721af435f81bb196204640d583e5078e1ec20ddc65b17460ec44ac41ab82320f9421c84350a3649f464d41198d7a448c9428bd11f46326a003c207006e04641db855b0caa001417584db05c2133c35e81ab07fa0824303865b037600bc0728257000e160c7d1905717ce3d345ef4007800a310c0038bec837706ec5ea41ab840e011401b8119076e195436186bf034e06ac0dd87a317a906ee0028bbf0ab61b0c35e858320c60d7c3e783e51eb645140f986090ae606845eb41ab840e011401b8119034e06641db855b0caa001426d84d5099e136401780e50376082c32d8c4320c63e8c3e787d321063cc439c85a7019a40b403385730356012c9428c1884170edc00286c309aa1afc4ac867f0762478c0d78c42837703941038045034e0edc32a86c30d7e12240dd89590416478c108c22f01e1082e35f8f4d166e327c20481af17f602cc33f41bb802219540728489005e06641db855b0cb606ec83187cf0fa63cc47ad87390526068c1d180670206012c7a68bfb184e3034036803b042906ee7a68c9e834f00140ee4119800a30e42ae865517960f14072802d04ae122408c8c4e806f011400282eb05c2082c01b8c39191e07e45068c8d078a2f2a01bc4cf09b60fec0228005042200dc2bf81a707d20edc59641a78022001417582e104161b0c3608c3f03f20fa43288a03143221441d086630b56154a01bc0450422133c26d83fb000a0bac170820b034e00dc2c28589076e0fa450181f9188e06ec61a41a7800a0bac170820b008a069c61f4037876e19342b082e907d2001435e85b121821f3c01b8f31180a0d9c14084490d250ba63268561007207e43464211800a1af46208caf0caa00e42b483b704220ba482a87cf1e623d6c14981a308924522174c5850b12000c0dd8c568423004465780050d861b042bf8cbb042216042c485530332315a108c005188215a435e90550f9e06861d98b48808b075402241199e9a322203fc1fb17b9011610386c305d60b9435f804500fe166422e865d046618c203fc07f000a0bac17084d505ca133c35e86bf074e08d410582e902322f546558cb9077a0f0c328884d0422282a08cc005034230f46298bcf023232a20d0c0050c9206845e08bbf17a608640fc89e5108e08420d0c005078603940d08c57188208642c6804d1f564a820d0c64909b6133c1ea86dd0ade16fc1fd923903410f56002884d10da07e410c8c3485d331a46378bc718da0f0c31e88c704222d0a03fc2eb05ca01fc7fd823505d2308409d8bc685d30ba41728ffb05720f5460d813b17810f5621083d502762f62210cffb09aa0b945de92a9077230940a3856f1f16300a1eac3d502762f521eac297258908462df86dc834f07e41f48a1a834300146278c8f179630e4648811983f20462022c2070022069c00286c305d61b0417082e50d7e011431d865d0cbe16ec2df82350416154c0d083ad117a2334426886d0c320ef463741a197822f1c5ea850317a501160d382eb0d820b9435e86bf0e3e0b2c2b68211046a06841d68bc1178e01145ea41a185d60b9411a80050d7e06bc6218c6f17aa316466280e30ace06845338243168506be0d791d314c10ef60028c4303f232e21d3c65f0a4e1c720d3cc510d861af45e68c67009a038c0d3856b0cbe423c3018c9f03e64a920d3cc67000a30ec36186bf193a07e40d3865d225d081e1d38207194a0eb45ed43a7874e32dc1de83d503aa317a1eac011040e) (ReplayFast.packedGroup 6 0x124425f416b89f605aa0fec1fd04a2202c126881c83fb2054457824f1091062623f88968237046c423886b049a21da08dc11b1092091c42e411b847e090c45740458f6e011205cc6591c6901160fe8323113607f4192887b01720624286804502361ae40fe830f1116218412d815b23421d143bd8113057e0a6410b8170831307f4194891282370114362811b03fa0c8c19483270a8e14fc2a886ad0d2239f40cc8e45002e008414b81271bd502e605c81fc808b07f402280b9864e20f2022c1fd065202e448b81fd06520c9443e886703ca224417a811b03120ca4192887d10ce090c4868021030a240c022826c83130ca419188a1057e044c0108017064e049c12d815b061e307c3c0877104ee040483e40b983fa0a440c4802103fa0c8c00b8327024e0c9400e80b90652151c2a886ad05a6060440942d38332208405082d304822182169cd7d1b0e0a5c6b9418983fa0624148c32510f50626148874503110a4635d815b03fa0c8c18783fb08da0b4c2a8853f05221c6434a846b11361aec0ad825b23422154205885888db14fc2a8888f11020a4438c869508d62214443840b8c32029c3fb43fb87f6061444443fb82b607f4191830f11361aec12d91a110c10b4e431924d113d06260fe83230a9a14fc2a8818905a6227c1488b2f0d2a01143c5860485a714340899255014e239a0c4c18511fd04c630685b5043608646c0411b8cf2046c0fe82db24ea19e408d829103fa0c9c41e88ff031220842a6853f21ca1e2c38b8604823707f4430840b24be243c205832906460c94193883d02b6226c17c86b90f3a15442a386ad0cf20c3c0cc80170042222c489887b04b607948d0846d0e8a0fec47f82d3026223d408d869d2296377410b8dec85a713c4172843d06b6143c169440b86520c8c192832709b2241448782f9107a226c0ad888b122621ec12d86f50a1a102a26cc32706520c8c192890f107a180c47f889b09b2244a301c54d0a8e1c6c31c866489b7115c81a44d986520fec17c832502b6222c43d81e508db1ae4187825b0f12201c3ae88e686bf063c41041fd8a7e154434286bf0d7a133c17084db1dd61a4443081fd069e1bcc38e80010c7623fc1af879d0c0611b48c188dd081e23aa236ceeb0d0a1af4301888f0d7e245c29f85510d222184170834f03fa1c7431d835f0f3a1bcc00083490576136c26784d924be3e0c1fb846d09660b2447c9295113d180e34286bd1dd614fc2a8869110c20b841a786bf03fa1c7431d835f0f3a23fc379800109b606640cd82f909c2180c2ec925f0cb61b2c7c182350ff201ec43d876503ca1e2c100869981ce2082301c6850d7a3bac29f85510d222184170834f0d7e07f438e863b06be1e7447f86f30002136c267918311b2103c473435f8de600041cf86bd0a9a06640cb8c4518b631c40fb81f917de32ec92f803707ca0fdc6598c930b120d7a1fdc6f7122507f634282e1069e2184775853f0aa21a1435e869109b6133c2a686f30e360004301869903fa1ee448483fb06de19443ce8c708d3314fc2a886bd0d2213542678cbb0d321e723dcc5e312091ede16592588f63144c29541fd83fa24242f288dc83fb179c2f188d483f71ec40fe81fb1c6d1ec66b481f91ad51e76487879d11151e9605982328f470edc860479d8d0223c23cac32706023c3a3aac14919b1055e3aa814b02aa055c66e47558eaa34940a48ce28eab054c0a38dbc8ea71d4c3aa813b028e36923aac75319c604cc67b47538296055409f8cd88e6f054c09d8df28dd71d747738f988dd30b840b346e186120272300c54d0a7e3b94184860124dd0946125825110b91ad63ae88e28d671a7414d46a58d4a0eb41dc8dc28d4b33841d08cde8d37003c00e87e90dae027234bc6bd061a3c3a347c8e70c222412346c3230d0b0bfc787429b84b60a6a2ebc5ed0d0a1bbc26484d31e660b7c2eb468585b60b8c79984cd0bad19f61058f708afb1a942be467b8c521bc2326c353215118fe2cc9064847308e490183528c5f0c9c76e462d8a2610d2315c3311669186e18a831315d21f2452645f1866202cc0bb45ef866215a22e4c23f1f31046608c86ec8b6302b400845ab85fe13bc063858102cd166e0be91dd0411163635286a101b11606953854b22cd15fe28987b88afb145437445698a262cd4008817a8aa70c1c36a454f8a2203022a5c06d0076004229ec17d0a070b6c0b444af89da144c1868167018e445459a817b00da004208cc59d1e66172c08c447980be0e5a23ac6bf066a3c1a1fec37301320ff221ac4eb0a55108601f9187070615e436c42158b9a01c41f140118022085215bc011056d0f5600890a6878f004493843bd8022498a1d9c01123710e9e0089086874700448d5438b802248021b6c0110c550d9e008919a86af004439b435380224692174c0110c590a4e00890cc841700448bc420980224592103c0110be1080e008911283d3004488741c7802217ba0ddc011221906ae0088f428107004404141a780220db20d0c01103d1064e0088684823300441a940d98022154a012c011004903361dc91f081373d542a083e280a70eac81c805280ff033c83640458e2a1f8c6e84039887613943db4007800e00e44f685e113e500e62f385e3154d001e55589f50bca2afa000c0070d7a081c00082e105ca1afc01c85bf259d)) (q (ReplayFast.packedGroup 6 0xd5e00785ee86a7003c2b44345801e1602169c00f0c990ade007859a8523003c2d5428f801e0d72128c00f051d021600780848023003c008424b801e0ada122c00f07a908e600786dc8417003c1e34209801e0ef2103c00f0745080e007838a83fb003c1b641f3801e0d9a0f4c00f06ad076e0078352838f003c10541bb801e08220d5c00f040d069e0078202833b003c0f4419b801e071a0ccc00f0375065e00781aa8107003c0414193801e069a08dc00f0325036600780d8804b003c012405580aa408a022c4c902f500862778526803b13bc829400f801e01140c888b0802f0c7c77b400f833a011408d800f115a005c125881a802f066c0cb824905a60d7a007c19d001e01141698345116208fc43d400f808a13bc0ce85130a561bcc1a281f303b60664007819b002e065c00e8021024a1b6400081d9059a0e9c19882450f322052010c04509de0674289852b068a07cc0fe90010332003c0cd8021032e44942e1865d097a07648b782cd065a08e4407411b91fe046c022854482370674128851309de15342a3853f0332003c0cb82d320a64004295811b05b605ec31c81dd01e6197c2e18ffb012605741bf8291028e1a94463411b808a046c12884ef20a61edc0cb819908da0efc0ec446d8332065c787800108a7170c0ee43bf808a067419682cd22de003c420853f0706067408d825109de066c0cb82490a9a1824289852b018a151c0cc801703ba03c42e1865d02e63d54148813b032e378c6ea8de9075a00b47d14291877e346c68a840511a109460ce811b008a144c277852b0e3e094480d8305052249643e382ad0fed0a4629f811b0aa2067402284ef0a2614ac38f8251060a1a4480d90a90d7e151c0cc80170042065c148839f0db21f747f784470eb21b843ce903507ca398c71b8e45204a3cfc3cb90a51cc90fee3938e76823706740228199032e1a5c186832d0236114c0ec411b833a1a5c1968199032e046c0ee435f88da22b208dc11b20fa01140cc81970cbe439434a81d883b707f41fd880e833b011445881831079062604980f28237046c34b404583121bcc5b5819b032e01141248821030220f20c4c53f008a06742a8847503b60b2c34882c90336065c12481f3068a0d7c73f879d10420624297435f8336065c02282490e360d7c47f41db808a0bf49378199032e076a3fbc2cd24b11fae27484bc8fd3144c3ef424b84960d123f1c30510811f7600780211fde043a3dbc7b711611e6643588b721fa229a370c4ef001e00740b386e10eb11e567d284dc8ec3029c4b4474b8cce172c33446d9896a3fca2d0c5a1045e40aa35ac05b238202f40b9927280ff0eb403f469b861a49d2281c17902ee1324281469988c6461a006c00d001204b2300cdbd026a349223ac19d0c0110b628c847487fb13e41fe42b3885a0aca347c2bf2529176e37d85da8baf1c242eb44af8d2e12ba33dc3330cf517a619185e886b713a41ad468d8dfa45ea342c50d24a90a4e1718292842b0fc410a4005800a3102318c005177d0cee380833a83ff0bd40ff4603a3ba468a2ffd18523950f1e18283c68bf7146492d45dda2de49aa175c31922fd0a4e17582928b6314542c686ec8a3b0c8c8ac41198a2a0c04194870d0232147223fd0190b6242a2185c30b0bfe30ba0cec47f03391516458818d104111fe18585dc868b11fc430419d8336067408d834488ff065c0cd82490d3104c60988d9f042e395a1a2c6bd246d0b5e19982ec84930c242a2411b868a22c416d83450492153429f82d7197e210408d8605065611fa16bc2db0c060b5c19583450492153429f85fa8c070b6c1a282490a9a14fc19785fb997e2104302847f88a6496216bd2590576092465f82db0492496442083450a9a0b6c16b85fb0a7e181443082f10c063e6446a88e10f1a47a430987fb059a0cb423f46038bf60bc47cc878d0f1e1fec3b086030bca1ad44864603a47e435a16bc5fb0492153429f887709f63c9483e8cbf108201ec0809259108e181443882bb0db247a42f2867905ae21a2229d1e905990d162298603068a4962301c6bd0d09114e18084528bf7241430185fb0de61bec458874b1225180e2fd88ff0c0622c43ca883c8c0741fc27686f31ec617ec37986bd1162244c47388f506021e643478f0f10f60c8c05387f7113517ee48287070bf623fa229c2490a9a14fc22945fb8dfa41fc489424990420924458868d018a180a2eec5fb24dd0fee0cc819b07f50926062801d04921c5c948830109f617748ca42498d1a1e5434b818f018a0c94919854d0a8e0ca4318853f0aa221d441d88fb1206028412486131b051a360c6868d0e3222c234ac28105991a368728697061a031435e853f0aa23c9434d88b116d61a341a88325065247ac34a846b0fba239c347889b107a23d443d80a50fed1f760c088428fb70cac15c47958d7a1e5234dc7150d350fee19983fa8fa71c3c8a947b78f6e244a029c40700a51f1e2a6854722a645f4387929a8f73144c0bd47b78df2243a3d2c4eb1f7d1e2628890a28e7f45f438f46ad896a14b20c4c1991c8e151c00b80210aa211ac09686b11bde3a0479f8297031239a2301c18d0322206a26cc25b0e7d11fe419895d11c111b642d823f10e90fee314823485a706640cd83310f490a462a3853f0332065c2e281dc84a31afc19a8f0e849f) (ReplayFast.packedGroup 6 0x17944c3449b893612622eac5d505d922c64c586111325223e37a925087171c441c5486d8612223a425c48f10d909fe13f884a8a8f0c8c2a343c7865a0f1a3a7c4a50af51ace18d86b28e0b1c143a7488191022c6a457c2cb0d251e8e2ad87a28d67045c3594257878a095a369c3ad1f45186e188861a83331c242eb819886bb103c4e04199860e1b540cc84cb0da617cc0ce835d11f922b65738b8b156213645bc48a583222292455c1851153269420789a68dab0c1c0cc86d4914f103c58148a59606103c57c4805900a2bdc2078b00900b106c2138af08d17146c2a245c9860e1a2c369453d834e05ea178c2f10b91140e27a8517100a022c29e40798a2e1b8403c808b01021b740d38178898b1ae434082bf04b6040c26240798a2e1b844518503034e1b7403c48a3860a04240b148a18a2e1af43e284fb1e4a445410a83af0f31227e10a886a913b063c4a8489b92ce24a4309896a82d7184c580407982fa0b8c03c853c807b06cc020803d02d5226649287618ec224ba2dacf4b023621220d5d16103ce07440e08f61203a211477481aa871718841c54131826216d244bc37307a522565c48a8d0c322eba442c88514f6028c4c8438b86520e2a449ca8f0e022a32448c515237d223e7e28844911b475443d449b9fa6126a43dc1df10f60762445c1dd25563d2a444c6f716e1083629b90c683d707ac106474b8cce1d2c31c4887a4864974087485b887a216a442c0a501422702441cafb0dee2bf2382c8830e0e1c145d6488191021c1c37f87051761220e58e87011645220644086f70df62c7a440cb210e022c9a43fcb250df62c722cbc4cb22d913de2d1859707ad082627b82088d531454354485790ae275a43ec7d5041921ee2b885c490db123443648798922406a43bcb3d1de22a8243ac3d707a215bc1c142d78d7e079c16b48738b8619a43728662841f083c1068041034109a629b853b0a7209a47c6487180b63d1a437c30902cd21b68be845d07e521ae76c869a90d3174403a83e288eb21a423a8ac690d311d41618a9690cf2a745918681161921963ae896890c721147714861881e25a2218c96f12f61a0449e427f886209fa42ec08710b9217e04d84dc90bb025c0d34079899a01e20d4c1e703511106220867687cf006c22183e683530c240d44845810e211242dc3090996110c7718167012e043a42cc517066205f40bd811f03b502f605e884d017a146c7e34857938a1a044cc485593ae1c044e8485393b21bdc4eb4851830a248a427c185123921360c28924909742d44b043a38726126a05ec517061202f419881e702fa05ec05a81a9034d02f64258517064e05ec08f85af017a213441840bd864e477418480bd2366002c1d192ac909b145c193817b023e47748ed81a123663cac95684cf04f1212e0c7819112a1136615f84d884471864111875c8387070c0ee4849802a002408747db803603dc80a41cd839a1f6a423c331095d211604b8024908718547f4483f8656411a41ec75d16fd20ee27284e716ad20e6379834a90530c54414483786e60ffa00bc613002d20ce38e8f3890630c9c054482f85862ada416cadf0226272a1abc4ef06ad130e261818d12e120961848824898725c42618181139520ae874872b0eb11b1e1828824898717a41488b1283ff1fcc35c923b0d8e130c0ff482986262a1214dc317053517a62f48b98904f3cb43df8fc50112080c269436f86de12fc93d45e9831e25c20d6c2ff064a06b2226c44d250e17a2412c4ef018e059c01d8823865a0f1c0368b34904341f41b38f24903f0c8c16480a88c2f13ec30b481d8e2e206e8f58350903313ac8ab48178e222daa40ac71b069520462d188108af315e41bd48138de60d3a408cf3f073a203e02f83f28f8f0cbc35186f08baf18842eb46a98d5219ea112c615063a0892393c7271de91e7619385170f3a16ba0bfc517034e05fa299c30d0a6643d43e3816a901b022404c802486db0cd41b6480b807e3f22404c071034d201628b843d09ea05e40be853d034e0b9483347fd83ca005a3fbcf2d06ce425a3eec30919791e6628b86dd02f21e6429e4533808614cc760869a8f8f461c34d457d8c4a15f23dbc5170b5e0c9c792907d0f3b0d9c0bd47998102069a370c443023e041484845038a061b7605780ad0049134e19881db02ed11b6352832d09ea05dc0be811d09a6094423686908d4b02bc87b46978de62daa34ac0af01e11a460cb90428b3702bc2cd468385fe0c9c15b4421861a13ec210816b008643241c185750d3519f61938045212d193680d8f2520fa0d9c854464789de3d8a31bc7130a5917ee287808c8bdf0d5404990ec8b6347542e245aba15211742fd459b815a065c1aa458d807e18da2c0c395072e14dc004837e8ad30dfc1ad435786123d140438167012e0d5a2a8c4b50db214b4276871e8a9b13bc1848f4506ce059a2a5c5130c8d151e17d8fae8a8b47f42a287050dfe2eca2a2d1fd16461bdc592453f84ba0b1c8fc8eb1004914be27a819708e511fe18480911e1911d615f82c1153911b612890af00f10f5655c8b930d022e9a1e3c513040605ea1dfc2f125250ebe1d784dc877b17c40d743a3804a043c043924684e7096c7de411984e61a0c0d1400f801e04621c5c00f0b610db6007847e86cf003c2a5435f801e19f21aec00f0b19))))) (q (q (q (ReplayFast.packedGroup 6 0x406c35290a9023a094445186dc86771c242eb86d5008f14dc02342b3826206440c2881f134906b635181c7033a1722023c62506bd007e2ac8047003e0644402401f835a011c098800f083a0cec5b1818f0a0204c4007801f0c4219d40988f25010213ec007851b090245bc10584bb084202bc84a806307a20aca19dc41d035a04c40c7896109f63c9465f80ff0d4a23140408547040a430c105886a835b011c0c88805031e04c402385fd0a02003c0d6881f0c420cec33a85db10a119d64a0860f0d1e045c34e8801126a1cbc8b78f0312bd176e46585db0c1e106c565433b89862d9456688cb06362d3450a8d9b1e2a0cea310cb6115a2183c34781170d3a2004553872f22de3c0c5ad45db8ffe1fcc19d841b142506b60c28131008e17f4280800f109e26cc0d6899b0c1e1a3c08b869d10022654397916f1e0626c20d6c9bb136e146c419897f06761fc43fd85db035a26222fec6fb11111206554868f15a5109e30781170901011e2ac842702621bfc37b81850bfa011c20e45fd8de6220c5b589ba808f3dd4023442782622dd42138131032206142fe8621103a26922fec00f026206440c285fd031e19d47ba894b153217c43478ac08ceb06140c88131134a265434791590646266a2fec5fd136517c635e8cbf0be118867ba8af88bfb3dd45794427832204c42138b748ab304c45ba44278ab2109a2dac8010e5e3c0a2acc13115f2472420e44278262109c554818f030a04c434789b912c22b4c09880ff16e611b63a78b5c884f003c5b1441d826216d217ed22905f9103e02b8fda84ff1ac479d8621236e454c19a86bf0cde19d435b82ed03e2460413f41bb822e1a7478140ff8d4a11b405681bb0d22065c16e808b04a2080c07f41318a3e04c21f9c3090122232214dc3090122234a098c191026109fe8c283f28363146419a91af215106ae08b829a8263063c0d58131114e06c4007841d102e09fc28c82fd066a477485486bf0f9202b42078207255a022c46683a70606430a207c5190d06205c207842716f22ac43a78b8a883b06c40078817081e233a0d5c8ab036206143cf81aa869b1e0c1ed8b00860708ac46842fd8a320cd48ee901b21521afc18085fd069a08ac20e413182620bf44a881b1030a476c181809102c60db44d642fd826206140d8800f061222ec261893312360cd428c864d056e254c3a7894c826306c40078329103e3bac2ac82fd0652061435f88c702621464854901b23ba04b407d82d70d69231e6ad88cb118d04c62138130918f272c92b88c691a7406c854800d0326058a468d20922f9233e2138b7c91730244184901b24ae003445c48cd8406406a383c1ed0e0d23268ed816301d3041436e80e88343024418491db1dc6058c35284cf020a06848b941b1832206c21aec18f12f906c61ae81b089031a74240435d86ba23242138bae919323241ae880491930d74007881f084e2322465c32701220f7495684c923ba3da40bd48c995ce2e6c307869d0d1e045c400872f22aa103c5bc916f1561231605984fe90670c8c65f8832907b09bc51f47db8d7a17c679291150fb6020410185f086bb0d7445344ff865a23140bb435d801e13fc1ae8695816603c227fc185107a0d7440f84ff081e2e3a27fcf7509fe103c5c644ff91761a548b784ff1192045c307869d0ffe20043f9872f0eea3c0c51148c9881e2b6234ac8c90d2a2152464c40f15661d3c5bd48c793ae27143a78998907b272c7ba88bb173e20f43ff87f3081e28743ba8b80918b1a9408e88c384a203a2429d1151fb641f23edcf25010241f418684fb065a1a94128819704161f6c2f6886a907b20f4541401f8df62dba007c00f10a6063c461801f12c1230e0c28853137122fe2f28b1e916b0b044a448538362214c1ae48a58082077243fd1fb04d921864c185e713a51c1e1958fae88ff146c43f919d0e0e2eba0d5c42713a102a619280a91e720bfc23f81ab0cb616ca42ac2ff25323f14128477785fe4a647e2910704a1003e00788ad114a230c3bb485188362d4a3bbc5b5001f003c0d8c18f10c102f60c2818f1249003e45280bd001e04940d88ede801f003c339c1851321003e05e88a5001e06144eb88a5017a06143cf88550652207c775879f13a217844d1899905ee136433989c50ff2495c94c87650eee261205ec0bd10a222b60c78960909f063c427485190a2214e46188a490a302f42dac185137104c628d89cd10a102f645280bd02621a5c0c7840f0b6a109c4b345b5881e145c34181250f6e01e421388ac8a8f41f435e82ff0646151c7ab826c8263109c05e818513a102f605e81310393063c4974131914a230c0c28991017b229405e8f75031e213445280bd0e2e45641a883230f8a439483e8f2523d617b404081c9221616d442486390186147c09840bd914a02f445f8b6a817b06144ec818510a602f445a48bf914a063c45f886111870c9c28b817b023e4774460c25101e522fe0c280bd13b2061437988b593ae06144c28775116a1fc245ec34705d902f605e88bb812203ca1aec18506b906c628a915f07160ca43f3817b0b5e047c0d886dc863f0c7c35d924c83931f142f98617007a43942f6811b05fe3c947e282510b7607240ee400f89f6003a0d8c1b10b7e077245ccfdb02c522de13c80a8916b1fec3ae89c08bab17541f148b38bc2) (q (ReplayFast.packedGroup 6 0x3aa17ec2fd0c4a263a33ac16b0f0506c637a81b08be317c438244278a0a109a139c4e504e519ce3808baa895b0bfc3b944a7894e46c2255c4ab09590ece17f83b2808f15040234131826228f2214c26b0851131617b84c4877b406c1de4119806a0462312c2fd1161168e2f388be8b3b1a045b9451b8b46419226bc03f01e5128e44d86190c2224b201cc4a3007100662ce862508da45bc1358429235a146c0f484d702fe13f428c80b721ee130c0c88019031e255449f86fb129918963f1846c8b3b09ac87084288b37016c90241fd83fa1672278c1151249135e27c860b0415126e1d68eb288ff16f42e080d888ab018c14241ed83da42120bfc3310dc243c40ed920b02fd10a60078428840f081c0b144298852115400f4429885211fc379924a88ff11b422ac4290f1602f2214c191030a46b43f188a8829b053467b42b38f160aca20ec5e308510bf617e86190c2a275217ec9c30c2626fa0e4c7c3093506c62f182f90ce904c6007867280e748c4039400f8362064420e81c9147e1f8c098800f003e0bf4449846c826304c4529441d836211fc20e8455147d11fe0d881c90d1628fa0e4c1b1039110760d8819114b50c0e12188428363166c0d884d709e211fc007841d06060bf638682fc883b1894380841c8c4b04c4553447f89ae1e2c23f44f18b361e7c26b436f8a320cd435f84f106de180a2cdc47f0d2e135a075c59b01d5135e0d88191153911fe0d8818f127911ce7ed88491fb10a1640890ad22f906c623f81b107e611cc32690a9015a0cd428c91dd050911ce00783350a32477480d811f0c490dbe26b84f106de11ca039c073004906c623f8519066a42a480d91dd03620c140f9923115aa003c096416b8c3205aa23fc68b08fd1a5e3c5801e8d171f8c00f447f83221dc434b81910ee211fc0c8868b0ee11e0e30a8b068ee31dc444e47738766003a3b8c2fb064e146c236835d22de3b940f984f9212e05a41d984a70976477426184d50ee21abc3b98619031e1e0c36b8ec88f07431445b4773831e25a23b8c327058a434c87b46d78d3a25221d9c4f9212e1e740b4430382622aaa090c0af02410a1621082070a320cd48ee901b001a0ecc854830522de20d41818284810b02bc36e8085106d189604280f288ff1bcc23f83070dae189239ed08108d919868188b8e8c4b46f400f46098e42484a181c6bf05420c0c176440384b60c5c8d084028be31bcc8db85448bdb0c746b8459d852608d22bec59b0a0507fe0ff878e8ae7131c945451d85ba4272279cd29028e36fa263c3b507820f0c69944a99a520eb4745446980b63dac8a3446780860dfa15ed199251109fe0059138847715cc11d860884ef12a45cc41bb825e11a437141998b3a036208dccbf023504be28281ba8237046c097881d057904be263811b08ce04bc0cc91a909e62e4c36d88a10d5e473c5cc84bb23d6129474a419984ee131a097c11b08ce131c15e812f17520c1c79d81990c4a09fa233c4c702360af43798709175209dc571807922de2e648fb8b9284ef1f6c15e41f5840e41f2097c2bd023604bc5d4418b8cc20d7a08dca2903160af408d87171eea1e7c79c84fb212e0d2c8728351061e040433c82bb17522ae417a825b04ee1dc454486bb03ca1e040ad89ce8317062c57141ad85ea1dcc0fa873c823728a42638695023606b455c411b857a062c01e84c70c9a41f416691a921ca1f1445085ed02361abc23381e10b8612b45d491cf1d2906b658b84c70de6062c32682cd23522ea4544823f18c206b2263c783162d046e08d85bb0af9062e15e851d03162c5c462878283170af401e85f1061a2104792808120fa1e4c4d48af515fe131c0cb81c503ba170c206818a898f3c94040907d1092131a3c9c2bd0be21e0e0c189ce8e4f1c9c0a9813d19f51c9e695813b1bed1b7e36f88010efa0baa37dc43b084d12a62548b408d4f1f843e342bd861a210415e8b688afb0b3419dc03d03c10af637d8ba0807b0c3427d9021007906b613582bd15c60bc418f878e83331c242be8198825f175c384833b025e1a9c0d646ff81823b6a37dc41117090c5618a87928def139c74c46d589da1c6429546b783ca08fc87c46b58fa621e472946878bce1a1c3ba46a3a3b21dd2343d1710ff119d63098428890b1bbc37687e10b3a44fc3588485222d14f628b853c84e309c432687268c430b24788446f89d211ba2fec2df03da46522f4c6870339151e2a383948bb7463c7bb86688b930c148b581050acf09440b44559873203c22a3c4790b3e3d3411b450187b216641e842d786120b5a13fc27f22a511b6159813111590ace098819115f2061420e82b3003e04c400783291372146414d901b076247748c2800d0766081c2804303860607c220ec547083a007c098864d109d10760988547083a06440c7894a883b003c2a384c3003e04c420e85190d0611b22a3c2b3003e003c20e83350a3222e480d83b123ba4614006812d06da03ec0c8801f0262003c57c8501866a1afc17f92ad05da07c486288d08903180c43488d107c504662b381188567007c35f8131056606440c790a909020c1412e9173084201cc4a588cd058a46ea240c01f056619340c781910a3204c4007851b090217a449a894b12c61d3c341895e89030acc00f800f0262193407f8b6308db2dcc2368aa88843) (ReplayFast.packedGroup 6 0x34c00680970d1605ea069c32705fe0d2400884c31dca207c193829101a6406c91382b30d5e1bcc1258879022e0adc070c0e119fd034e17f8327103e04140438011098600f414880d306ce208402d909709aa213c422886d09be23ac47480fb11ae0c5c0f184a5098a0b2c45140d3903e0044772829121522dac3798879056e0acc06942b7807a207c00884c30522214447482b70fee18648b78414807b207c19382ff007a079c0828097010e03ec269884503b60f8201ec81f064e0bfc01e810582d2231426491dc807b207c00884c3052213cc01d803d22de041426982d3025a46142cd85eb0c1a23ac3fb84158376235a15bc8eb11461a3c3fb403d80220a440c780110986207c279803b0522105415b87d710a600f408784bb05661abc84a801b01f608a40ee863f049603846a78cff08f6351a279c81f0022425c33e84f90bfd105640f829100760adc7ed901b05661abc20a42b7903e0c9c17f8fc5056e20dc269441587aa1a4c20a8e7c8497347409d8dec83e30bfc911416389e6054c0a48ce68023207c0788011119602cc04580810dba03ec86281f1015e092c14884bb094e48248be885480230c9c17f816302d213248f7817b015a0034008485590aa0c9c3c580c505220bfc15986af118a022c128808101f608140f890c5000614e42a08ec907063d2c79f8ead1c9e3ae41f483a1080a23b2462c16302d23da40224879814623aa2f5c245040617ac41bc51905220acc2648f2b06ce034e35780d28bd70c9c8f7801102f513560628087064e17ac84b40fb864e0bfc26a91ef02f603ec00882ed099e425a26ac32705fe132426a8f57212d0cfe5a78879082620da0d0c1850586106c479818d03060cfc0c784290342231421084ff08e620741ae8277003d24362e181de921722c420880889213101c21949078ade15d433449059a6a0e846a049038ca2192432a8ed09203075c33148fb877223ea47fc5111f9e149a2e7c69b061a173c7924277813e142435b400f801e09da47ec00f150d046e007811a87ab003c1ea4053801e014a47dc00f226d23e600789c691ef003c90748f5801e289a479c00f235123c6007919091df003c79448ed801e42da475c00f128923a6007892a91cf003c4f148e5801e2632219c00f0865238e0078b688873003c21c4437801e10da470c00f1495237e0078a9491bb003c56748db801e2b1246cc00f15c9235e007896c91ab003c5ac48d3801e2c22467c00f14fd23360078b0e9193003c4da48c7801e267a45fc00f132d22e600789a8916f003c58c48b1801e2bd2456c00f15d922ae0078b149153003c4f848a7801e2a92451c00f127122860078ab4913b003c54d4899801e2aea449c00f13f122260078980910b003c50b4883801e27f243fc00f144121e60078b8290d7003c5bb4865801e2b5a428c00f12c9213e0078974909b003c5364843801e295a41bc00f16cd20ce0078ba0904f003c557481d801e2e12402c00f16d91fde00789768fd7003c54547db801e28b23e9c00f12ad1f1e03183d28f7f0f5c3c183d28f1f02d41e34783896e42aa2fbc5f724691dc64a8873d83062492386c18113591b0e288852d0fd614aa2fdc4b50bf5021605684550d7e1a9c08e8203088e021444b84dd0b9a11fa2a6c54d20351b062b58f0081b31b0436180d88df70ccc30f4257805e156c12b46e189de45aa365c05f21590efe00789f114563bc4510409d9b36201c39883be80e301c404e4573801e27c451581bd1441131e2b984c7078a0ee47544625801e1a4c1ea8e9a8bc3003c5a040e781ce39aa139c00f1272253c4ba8977128a25b437c82728a3f298c51b8a4304e629a2270c00f15c512b625684e10e061be45d744e1963a1bd459244ad975a2ecc37e8b2288e7003c5144429801e273a20dc00f1571028e00780a2882b03846b040a395ae104c56740a1801e028c0508a7686bb003c54442b3801e48720c8c5e30bc227ea0c7c00f12e506160078b16817b003c5c34089801e2bfa01cc00f174d007e5d4800f8322003a00cc09f0d6d003e044851f001e106c370818f003224f4159801f09f2425c080818f030a1b8428f80bd095a130c01c835d0d1e1e0c4a443e180c216a2007c089056610a420d86e1003e063c05e8327001e11cc1f082f70c4a24bc37084e10a3e21943ff87f30d9617648d38969082a256a312c41b06bb1b84159835c817b1b8405e441b8a3e189444e4089831e02220b5c16b0ee1022620d808888db0b6c0bd441b88361e3c20d851f0c4a254a20dc51f0f7e4a4423640898e1a02243c78089163e106c58240898a3e1bec3df87c7095a130c04480190e7a24ec34789468e7b147c4a4868f083624da044c30d24461bec88a8f25056603043e98089040624bc39e82c90e4d1f4e28f846c8f8f1bec42647bf8df62542386c18f05661c3437d86e1164d1e4e35e887e8f0724943c1896e8f1f1b844bd478385fe209a3b9c69d13451dc652c861114a91cf630c889a88e70c9c27c82ff1e5a425c3df84728e1b0acc4be470181f2043a37dc51f0e790ace159851f08da06440c7818912a10ace28f82b3017a147c23690a909f21fdc80d46e18a3e0aca36bc88511311b4636b897c8d2f0e5c013805f02ed0d7e29b906483170cbc2eb86ef03160d7c26485f30da11a2e26481688c4b062423640eb8126))) (q (q (ReplayFast.packedGroup 6 0x3fc8b78ae7029a2af45d784ad0d1d053680d800d06da42a405683350d7e144c2778355090100664198019089211dc19c85c70a26092c19687b9166a047412c86bf0d4e111c83f84ef0842053426e8abd10d23cec379874f1759096619686c7095e2af4256874f1761092e00c84a515ce186c28985c7175e2a3419a84ef0fca19348ee8a2f175a17240f284e5098a2af200cc6db0a0a20cc2e3801915ce22540dd40199066171c54687e5145e1b6c19c832d095e2cd45c484ad0031088e21e8443021d06be276855283570c1406386e121520d9c80d41a590661d7c58e409d813a220c12388e6832b01041b64151823600e2098c6f302361d6c382409d8486093442140838c26198200bc01115de178400b90a9015a144c80d86bf0b8e18ec0418125023a1a9c27780ff029a111c26e886907c645f42a08fd3055a21ea041cac90582005c19a85e10b8e144c31d81310bc202141898247002e42a404f8b4916721c0c17986151f321e343b38fe90fca283200bc5e1010a0654123801716961bf40418ac905822cfc18a82cf05a9020e2f0808309da054408f809c82cb1fec3ae8b38813b44543cc40838bc2004431d871f0c5a027200bc5e1010a0654189824702a2171c31d832d023a2cd40d7809f002e2cec0418a111fd21da43c88411166218b437982f105861b1c55140838fca178200bc5e1065a2cd404f86a5024a021412380110dfa059459985052386005c3fe880705a228143988f9901062a7a0b2c6fd0bc20cb459a809f010a142420886b702ca04943f280ff21021b1c5038a0f14121d3c4f541658fca280a0a8cb4b1672104459685e1010a144c0bd830f065a065459c815102ca05e4171863b077a3e1c008862d0e3e027c34685090446201c35b80170e620b441a18de906160a344fb419580222bba0b2c5e1002202141238aee82b3178c17c8311049a0b0474c41518dfa2d2a0a7d18f10f9044604e841708462d4204ecb3908222cb2042c5c7010a05440888a7a810b021431685c7013902162e38085013b05640a740858b8e29ec27580850e26171c548809d15061b64088409d810a171c317809d0de61bd43168a7d082229c204ec09d0876129421380850c5e171c5478a4f0e9e20f2088c41714cd021604281510b8e044453341518a263fba088c5c7082e29ea042c085013b171c5404085822202140a88165024a11242e3863b0fca01e40ca84ad013a0b041618a34813b4a340d28a51148e02744ee41a5834a13645208a39013a276a0d2ca9314fa02744f4419580f213bc28986bd210209b43c98f25113e0f9a0b2c5c7150a20a437e87e513c2059404e8a7482cb0b041618a490d8e28ea0a8c08502a204440428195089218ec0d287030a26171c19a812502621f9c85480ad0a7a406c08f85ab23ba13bc03c825108ea0b340b281010086147c4468286834b171c85480ad20360a3c547419582a205d627786d882a3171c5414085810a053e2e38a7a810b0214208814e810b406c8548513066a477423b84490b8e18ec20b815102b213ac0428f6906a905662088a6e82a3171c0a8841114bd054625e87a4829f05440a78b3482a3171c16d832d02a2210453941518c2206ec4208a44829f02b42e38a910b8e18ec30881bb14de171c3168a4f0e3e44541e3414d865a2cd4289817b024a171c3d28085097904c6276870b090a14a2088c5c714b5041628285b51df103ee008842881cf06947c8875481a7034c0a6815902a23362069ccf11be6053c6d140bd916625fc2f189ba814b21844db403d822a045c4d0401180220c9c28b817b023e4774460803d0522063a051cdb9012f051c68c403d80220a441d9803d012e205c19f4097900a104c05e403d802200f43ce8cce807b00442d783b3007a03149568fd7007e0c9c28b817b10620294051848f0db6025c148868321be1302052c3270022145c0bd86830b5e0ecc0ca91b52559028e36d8011012e20c428b86830f6e0a4405182cb115e170c1ea84ab01cd028e41882ff00220ecc06285af007a464c26f84cf0996049414882cb01460c6c5b586f310620aec19380110a2e05ec08886830b5e1edc092829105fe0f540ee81b5039208a4176825905321dec3f983bf0d9200e204bcb6b00221edc148871c807b0044193851702f621746674011807a207c00884c30522029404b88eb11d2214434e86190dc606ec40088d70efa45bc0d588a2812f0294193803d0022130c40f80d3230a462427e811105222dac3798105012e03ec4704105814a0c9c01e80110986207c0699185231213f4088829110ca1a74347860f104e20048b7872f1e0621aa04bcb6b0de6029404b881f0022130c148861921fa224c34781bb115245bc09840a581a60c9c01e8011103e46148c48175012e0a4428c87f70fb61fac12080bd014a038c66940d3812e00f440f801109860c9c148901b01a620c415d81050fd623643ed8241022e307460f8eeb11320acc2014105852200f404b80d316d61bcc40f810510ca238487e8892820b041400884c3022e034c193817b09fa025c148869d0d1e183c400872f1e0604c48b7882721fa22a2098c87f21fa21aa082c0110986045c193817b09fa406c01e82910fd603ee34e868f0c1e04c4400916f0e5e3c0c46740d3864e406c40f801105220bfc4758813056d025e40f832705fe) (ReplayFast.packedGroup 6 0x5843f28a0d0eea05943f84175831a256a0b0c5e10db61bcc0ff84ed0f6219fa093c2bd07b101860ea82af07b2081c09380d906ee0ecc15480611e96216409382e1099e0aa40308f4702cd049e09383b302ea0aba093c2a903aa0abc1eb83b3092612541ec8061040e3d2c0b08373206a049c08f81a703b607b2093c2a900c2049c0798fa11ac6063a0b0c16103aa0abc1d983d9055201841038f4b03920aec0de801110b20dd48cb91d1222a333c13988a30206235a0dec1d1055201847a38127037a4ab405541bda4ee0c244369187203905861d981d5055e0f5c24a8207055201847a581c902360ec47a4812701e603c47c4822d04520bb40b082ff23f6085433188330e4622040de42af83aa0abc7a682fa85af0dfc957837c855f19fc1548061040e3d2c1d98517055e40041d887d2855f0044800818d1159081e1d981d50552018490685a70b4a0bec10385170932132c008811f0a2e149c456818d11821f4a103c12701fa126428785e083930ecc15482070a2a01843f381c901fa049a103c2af0552018419986bf05ae049c77f832901e2006c18281f324ee081a194c2a905ae0ecc28a81d51f123de424b82fb07ae19fa16bc2af05520ecc28a82cb03aa0ec48548f8922fa125c17d83d7200222b40c687d2855f0ecc28a86bf05520efc194918b0c6e0b5c1d890a9031e3e241148ef522fa0d1c15742d785520ca48c586bf00c23d247a3812705ae3e2411488bd0ddd0b5e078818f199e425c16b84f924ed0efe15482cc876741cc0ea83d707661784800867e877b0ccc77e43b383aa0bea16cc1e504860b621d3cabd175a1a045ca436d860a01e435f901b066a0c043e4800d230a0e9c10390c30ba623421b2cfcd031d0c0680d805b21510286050842880fb00e404b807d1f9901de03b82ec853b145c2984241825e1dfc14e40b381e6170c07886670cd202cc05783ed111505e6091851702f2047c46141238a2e02bc091407d90660d9401c836d1066046c0c7881b0c2e0c043389291217a222445f88c7119223940f2824100fa0bd43e290e520fa096c15f85d90cf204043b1436d82a206040c743658e2e00e20fec33303f90d8603a845e861f0b9c7f0430b9b6e192c6dc42fb86160bec1878d3c86b72ebc3a08ae6869b3d4c7aa4343822a045c4ce433f9b4e04ec67343278a764af218ed0cf1c610c6e3398832862f197438e43159cda18f473742f189da046a133c44104ce04a216ac5e516e500ce1f580330b6e10e2160c599135d0a6e35e82d4841f083c2b4428d828e04ec6d6426999da04cc680419592f206544a8420f86b6010c77741ff96921be45a541bd851a18f43208ed4832b1bf44be415983ba07841558fd4826322d44a84121913a22dc46984d911b5027626084ab1d25025e08d818e812315143908624811302440088089012e1f8c20888b08123025c0a887e322de024427284e711a9024604b81510c7602440088695013a1c0c0908313026206540ac88dd082221920cac2f30236224c3f188f5110a0b0437b413182a21c0c04b80910d2a004408d863b0fc6108447a86070e4623f437f41218d2a0d7204bc0110d2a024404e811b0c76025c382812111ce220c4548313058615cc281857d015a02bc47a8607032e028a090c0110242227431d811b012e1c140a8812511b61364469857d121504860a885e3002218ec08d80970e0a1a54048809d024a048446f815909ca139c45080eb114d048609288f105f20b0c0748e99037a139c46780eb109903a618981e503fe0bc204bc18900221a54048809d023618ec47a8607012e1c8c4408e76812f0244008811b0c761a5404e88f50c0e046c80d80971b720db4006813107f502463ee80910242476c07441218c76004434a812124ae046c44087230342189416681250976129c47e80c11d95048673a8011023618ec35f83350242406c14d83090122065408f807903d609a48ae4121862a048480d87dd0612024408e820e832b06543ee43158022046c31d915d1cea046c31d820d0d2a40aa188c41111c50c3e18583ab1a910b4e024840721960b4a185c2fb07820ea469f42fb878a0f0c24d42d58d7e12b400042d3875a2422143c8570306219a0b5c28702d62c82168c4cb21b50a3e7fa86d90701008e14783b700450b3e286888e856f04f40a98cf882e31e0c1dd40a7863a142c05381710c324712148ca7b0c222a42147c28f07720e8469f428f9a660eb4750428d9db6192c76b428782d619d452e4259899a42620d2c4cd211905360d28183029a14d44558647162106960d2824b83062c720d2c2cb02da06044bc814d10661c641378ae70226060c5cd824b0e32143c5b781a509de1f9401086d90c0e28bc247867f0bba179c48281530951092e7fa8b6f172a069427787e50db2181c517867f0bba179c1b28e00829b06044bc818316de0534419824b0e261bcc0d2861d0fca141c23b816d175e28bc19086a30eea2b9c3f8844f0899092e379850702b622ac8b787e5161627fc21d84e3034a1ae43ba834d0fe105360c18b1d05f60d843388ae7106612745c48baf08162a3200cc0190306274200cc9791066053400c832d095d00664bc8833029a00645738117058225e483f85c706721f9423b86af151a2e545d78a2f22de1aec34e8abd059a320c201414d9066006423b8339172a)) (q (ReplayFast.packedGroup 6 0x96c17a82d8863f0af44b042438302090a18ec961124e179c4bd431b8736008a18cc1a708c2008a18bc185062b060c21441998cde06620c3c86710ae061c2184307860e09cc1388eaa860f3adc0d88ea480cf0e7c03342fb873e10ca178c39f08710bb61cf843685d70e7c83842d5873e0da2169c39f1f2d0b3e1cf838e858b0e7c7d94017884a005a161c419002d0afe20b8016857b103400b42af885e005a14ec3b9002d0a461db8016851f0f0c00b428d875a005a140c3ab002d09ce1d4801684e30e8400b426f878a005a134c3c1002d05b67a9816c84bb390418e424381f63f32119c28d04d108b61d682d284531b9418b4033876e00ca0a7d0e9029d089e01788fa844b1e3c315418b8e12062a10fc2430449082e32c86c0835f374408d406f835e01ba042c085011108263f4811a82ff05fc93c4207971e1be45c641cba51e07a20d8c3b5002d06b6611895c81ab0354419417d8e4a1c8431d81ca821b05ac0c680e781ce25e205ec5d509b9029e05380bd0985029e24e84ef0c3a0f7405386f306960432097ce03002e0ee467f410d8f160a2c357850d0d76004409583190226056c080817d0362081c53789e714f60f6c0d6810d150204bc21d833c835b0c64089815b147e096c17582bf0ef606b46f642078d76044c0ad840b143e14d455982bf080506c62868a8316fe1d242f6417d82b61a745128a8316fe17b43a2831f0a6a2ada053c49d05161abc008812b022605f41a58e250d3a2a0c0538b7e82fb1e2c27783dd093a0a2c357861d06721c6438d8607040e082408690e10362000c105817c83631a745128b9d107606c4541420b843e0b52104cbad145e2dbc3518b9a840f181c14586af040e1b7c0038002840f1a743a08a2516c62e7455b82f909b20b3c5c88777150502f60c084770c3a081c307868f10021cbc09780bc840f20e410381810ec1081e1038181093a25f2103c4c322961d1c397877d0d6604bc0c0861d017b24f4086896e814b02f4052420381e2063a0f9c90303e60c520ffcfcf051d07ce320864b1ce501962d380650a1e3cfa0f6c36702ad050e4a88137858624f2073c4a31136185449840d381a604dc0734075842a01d41f1413f8286055409f8cfa8287383409d8d4c80eb01d40774139a2163d52041c89501060a42069c0d30c0204e40a18cdc837b06f400b401b8036005406141e9898e0f6400b4145935a1bf44ec41418846005a09bc137028a050467141b9957a0b0c58e419b814618f468d81471b7501be08d806e82ff0bc4276806e82fb087c50087191461035631d86f31dea063c08d80d50e0905b6839906504650356379847d01a905961c3801681ab18ec3798ef5031e046c18d803881a30cac7e540cb83120e0a05bcdc1028e34b205ac65d215a069a04cc6d112e101ce34a809900e6144c1b24073816a01cc1f883f9066205f40bd860306ce1ba205ac07307e20fe405a80170a2e02dc2dc839101a902de2fa80d1033502660b681b880e700440398099019602d400b857f02fd01ce065809902ca18ec05b80728133026442c41b9903203ea039c1cb00e505fe85691e71e7d059628c88110cf501ce0b2807281ab02d406a8016819702d400b85c30196035644b885881a3036491540cb816a02dc065862b016a005c05b85c30cc608bc0ef40cb8c76005c2e191770cc61abc34a8213031e07b41598e5d1d1a3a5c00180d50aae36340dc822f1c9902de05a80170b86198c31386230cd245dc00882cd0412499428981e8816b0e7c05a80b709d6455c16680cb01a245bc25e40d1816e02d4275915702fe0b32065c7a5016f02d406880b702d207cc16640b58196034405a80b703da13ac8ab820b08e907b60d08fb903b7138415f841a839325ec4be86f912a1032e06880b7073e18ec0ed81c9037a11747ac85ab0196199a0edc7890a2613ac0ed852a839302d405b86950662063c03e8ccf0d8a0fd401f83ef0a7a0094008842d02ca07220edc63b03b601f436280110e41076e1cf80d1016e032c7ac81bd0de60004198851309d63efc0bd901f0eb240d407e880c819702dc1cf83310196117434b834d0cc6145c16f85f902f60d24964808d0e41072e362807c82cb01f436285f08197059406540d186622cd406841c985661822068c695053a0344261839f0a8e18ec03e86c50be242a436282b30d5e1c8476183871039034614e839f0a8e1a548b3818f044e130c15986af103a0e1c6ca80d11ccd06f68778d21075a3a0a0d3c3d705f6005a08cc66b023105de8b784bb094e3b3a039c72111e60acc909402387a6008c00b406f8d8a063c037807d0c7601cc0bac27102d305b407d40739f8e063a037c06f04de02aa037c25d060e1af4037870700e6072c0fa40738d7a01bc3dd830722e6063c16284fb20fa09c48fa85fc80df0cb412e86bd00de41f414085ce80df445435e830722e60cb4039817d02ee1324101806f02d101ce869807281d3178c0744165878a0eb474440eb88ae165a00bc017169605940758aee82cb004433f40178bc2005c24e8aee802f19fc2f081650e1e2d0c00b817482cb05d433f85e1002e2d0c35a86c282c31444389843481d705842f0867f02ea171c5338165165a2ce43ae87ff0fe617840ba867f002e2d0c3f48b490fc603ac43b41658bc205d433f801716861fa45a485c714ce) (ReplayFast.packedGroup 6 0xcbc023818f013a046c2eb818b0c5202fc0508121036a19a42fc85f3033a071c13286ed09a219dc25d8126836b0e5425c81b4824319643e240ab82360ce4055409d8c76027403e86890e1200e204ec09d021f061408d831481d303cc8c381e8813b47fc3cf811b0d8a145404e90890d521bcc0908183138a0bac45f409d82361b141ea86931f86063c0d080e9059a027472d810f1b160d7410b8e4b0f8603b490c85c301260db2087c27f0036043c8f98dc1026637e2074c11b0d8a0f543498fc3031e1a24448865d040609fc00d810f06aa03a4079825122c60e4c1b6d0ab004503a6260845d01d1046e05b818f031a00440c240b78022068408d901b21520c04079836706da09441ea8693023a0b3405b40b9817203ca1b6c3f308420db205ec111211d01de03b80bc86a710444bc42e583062542170c4ef05ca0b841a981668767058c6948367027637d21d8c153027a33ba1d6c3ad02a6052466d43ad9a22051c6d843ab89ea3f142b343a980461a640d343a18b2a0c4e08885c4860f12442284303809a43cc88d42f3805a019a157c2af002e2dba114c5910cd608a206ac3a701a9044608885bf0b820bcc5b782bd17110bce2df81110b820bcc4bc82c3171104462b7856b06064a8c2e081108607170415782bf12d10bce2b7856b2545091e04286510c7a398414e8d1a810b0214138828d1a690216751829d1a8100760c48b63003a10445bf401d97360214277801d16262e7c38d915705fe0d3c4e58323014e2b7a00ec3030de6091c27783dd144a2e7400e882f0fc63c241c78b6300f6441c3438a82803b091c5ce8b9b003a0eac27783dd144a1a545418b7f047e0bca181c54b07550bbe33386cb0045091e5cd82090755032e2b780ca81d30ccc18340858742021424e83ab16250216854809f0356127483f84ef07ba2c4c41783a9010a0c4c12382ef1f321e343b383ad144a0c4c123830301d22e021d6caad060627ba00ec01d173d0eae0c189ca87531c0c5ce43a1803a2e6a19ec4671fca14dc19e80131ea90e7e7d58066873b060c4e0439b99ca0a0467043919e4a181a1c7c4ef0b910bce17986f90dd50e1e3a78a9c86ef0ddc6a543799c0e0a3467b42b5873a41cc15a4377851a3ad211ec7872066009c11e4375853a3542152c6cd05490dce2ce8b5e80ef01dc26e40d581aa3a941468d3881ab0a7406a436995f2179c500433d8a720de41f141919646064419e89fe867f0cfc0a3813319f10cf62f185a316dd0cce87480f285db3bb43ae42eb89b2231a142c455101e0a12174d03501e50b5623480f0859f456401c40d1859206fc068422781ca194411340538b161014324805284bb241c940422389b649a20dac1b504d209cc6c941b59b220a046cb40db9a7609c46a340d584e23512037c5e900dd02e601f802280a7014c16240498092340a03fc50f1ec9012602481551c5d014e3d782ec8093340c16a80d5096e02e471880490c9638cc0298023230e359c0148e2d0b0e097431d807f1af216840ee40539a06035405c804904ba0b5425a83c9027637543e390ac8093340c16a80d5096a02e471880db1af2033c02480531c5a0f24715855b005e41cc68182d5017238c4713858902b3019c82e85ac81b7340c16a80d5096a06d471380db1c5a3cf409d8dd481b7036c6b381b51c4e340c11182d501aa12dc05c8e31070a161c0278023230e38cc2ab85ad0fb21f340ac8e3481b706d47138d0304460b5405c8e3101b600a40198e2b079238b42c3804f123e019c71a873302b308bc7c48f9502b20aa41678adb1c7106d605c81b503b9088e71481531a05035606a8e2b05aa088c7168d03005e02e4718855b05d21f3c79882eb0892340c09d8dd5091e12ea174c2e9044638b405c8e3101aa38ac2ad82d5066638e424686cb219e38d42c185ac866702e471880d51c56156c16a8585238d0ba66818d79019e080a111c0d501720e1401140d59a06035416a8d03079238b402780b91c62161c174847709660b3c3d487b306660cf40ee822f1f12056414582a9058e38e46ea9017026a38dc6d7869300863db4111811b0e52127a19ecd031af2033c0c7805301da192c8c38e3286670b5468183c91c5a013c05c8e310b0e11dc16787a70f0a12cc8678e351066101433182ed230e036c6b342e99a0612ec23181471b5d0b5605c8e3104de340a114c055052e1a7a05ccd03067a38b405c85931c4e075406ac1531c5102e619e8e2d051a03542de85c101720f3c715802f009e08a416a82c506661eb216ac02f051a013c2028e3505aa0ba416987a106671cec071806685d315842b28e331c6e172c8148f5103321bea16ac41305a908a619e8e2d051a035425b85bd0b8202e41e78e2b005e013c07180670da61cd43998e351e623e5489e822905a60b56208833312f108a62b085651c6638dc2e590291ea21b3490382e90d25035607180b901aa38ec419833d1c5a0a341e78e2b005e013c03386d3031e1cd43998e3502363cc47ca82291c72163c16782c508ee104485d82d4869b1ebc17d40b9867a38b414683cf1c56038c31d8227069a38cc2c580b8869b18ec14682271c66196471a840505da1ebc89e434980120e0219ecffb1baa0f34681829d026a38ac80f8dae8667340c07880f3028e04ec6d783671ba90ca623c80f085eb354c1468ebc85b3)))) (q (q (ReplayFast.packedGroup 6 0x96c0bd805f08f20cc41c68252839712f4090c1210396021a090c1cb03d6056c18f8559024107ae1dd85750fda0a540e582a503420d1c0f58606854b072c8c781df04c20b4415241cb8cbe072a14ac29502ad0e4645d83908397069c0f481cb231d0f1e26b8f80863f197c0ad831283630b0c18f412183620482087c10f078e34c41388d3c8397090c2c081ca814b02940c18190878f0a3414e8e9e836309a413981b11d410f1617885b7242107fe2b781fe857f0afc1618978878743ac26e412182423a7c1408ea8824309c41488eb2801b048400642e185c200321e0cf3500190efe858800c803b0074006438f871e00321decf09001901fe03f800c87732094006406580ca00321dbc5fb0019029e053800c876b11bc006416182c2003216bc2d70019083e107800c875718bc006417182e200321d1cf6300190e4e363800c8043008400641ff83fe00321c5c6ad0019096612c800c85a30b44006437991fe00320d2c1a5001906ae0d5800c86df1b840064225844a00321b6c6c300190d963df800c86bb18840064357905600321a6c6d500190d1624e800c864b211c00643219046003218bc54b00190c562a8800c811b023400643118db20032184c61f00190bde2a7800c85e712bc00642ef868a0032176c64300190ac6158800c85d7403c00642e38c3a0032167d0b300190b16597800c8583414400642b3a0a60032063c0c70019035e06b800c855f2cd4006429988d60032132c529001909867f6800c84b7422c006424f9e220032124c75900190916800800c84873fd400642379f9e003210ecfbf0019086e3ef800c842f3fbc00642099efe0032101c50f00190806290800c83cf12c400641e5896e00320f1c4b50019077e274800c83b71c5400641c78e1e00320e0c511001906de289800c83531c6c00641a18e3200320cec71300190666296800c832f14ac006418f8a4e00320c2c525001905f6291800c82f313bc006417789da00320b4c4eb0019056e1d28cbf041901d62e6807482ab1b2c0784151877a00320a5d06520e608da096d2111f4e0bca091c6491abd046e202858b0281040e34a863281f70034275859520523b8431940ef9c1237b44778d74816f41fc00640b38296051c6a540ad85961c7a054c4dd08be1c0204ec00d00021bcc32140979c860032048c4f11bf1021e157811b12c101f67a2800c80f3055494e4039903e00341928edd01ae021c789861d0612079c1ab803901c601e403e81c102a2065c7ab88af10ae2f5a03ec00d06ae01e44d1800d093a33041ab861d01ae1bcc2d485b31dca21a403e86af0fca130c438807913b200e407191e080fb00343f284ef0a1e216c26e8001096a05a203cc181007300343f28ee512c2205404e8978801b00e4121818f0f1620740068311106501163208e7a801f177c2f18f92801b025c37980390a6a024404b86f30486063c006800f0cd203c4121818f1f12007e0db81dc801f024401c80970de6090c0c783510c7601f43c588e31e72003432c85c303ae456c07880f308e6117412e85e70109003604b86f30c76024403e86b90486063c0068667001e00e421484e102b623dc08980450836096c79c834b05c60d441ae81d701e2092404f847323421d14342801e808b1bcc29a400f80f2061400680970de61ef4048812b11f2199c2e18045001e12fc1bc4097812e1e7c01c4097801a10a4048863b00fa00e400f809709c2044c121818f0f16238c3ba847301521d341ae809f103a0bb434240978122138400f80910072025c3fc87650fe21fec3a18243031e1e2c31d807d01f6238c4ae81130d0a027c3a680ef08e601ec17c85e7015a43841ae40ad83ca086c10040978fe21de43fd8743003e024401c863b00fa1ae40ed80fb09c2106c0ad832112ba044c17b825b0c1a1a1414c8781013e08740f1866d06b9024640f80388113024c7bd4079830600342144039862e00360088243031e0224091800d0072025c03c8179059a024405683ab0d220b6c045853c8113003401c8243012e0acc357801102fa15140d08e9d02ee0b32006c243031e42a40568335001a14f404580f2801b090c0c78285001a00e434a87e7011220cc0d080b3016e0d74166890d097e003c72480bd020502de121818f22de02da059d01b00720c0409680f50486063c85483350a3202dc35f91531e7648248c6819906de21a427a8602801b406c18080390486063c34a87e7011220cc05b809723fe1c440ce81c7231a02cc7b4800d049e3f8c0d441c78e22454a0dac4d724d106a61b78470833b42a405687111e760e2c12285bf06d607720c5c27119e905d60ec81df0082427a0b4c06d01760d9c1d1415582aa1cda0a8c1a9038200920a0c34d0589049e3298de482431534854411b82820abc4bc410f851e09cc0d88d2e82073a3c1408e8681ff044478e409d882225a2023c1110b6101163de878704c100e60b4836501fe00e4419808902ea063a01cc32d00220d9427f86a5015a00e42e4853f023a011201cc011024a00e436280470d26151439083d5094e12ec76640918342024201cc039018a0d9419682ce8073063c1048038808f043c8ff80470f3e027408d86c507aa1a4c25d84a7062a22e446988cd113a04540818e0f081e372a055c6cb05824192050c0f1230e0bba023c63b00fa054405587c10072) (q (ReplayFast.packedGroup 6 0x58c19f806d059a490402d82a1004a0a9c190826701fa026c0be871f0402023c26e86f10ba242b4434847f206a008a04dc309095a35740a38dd2810b01fc0f1802900220cfc1a582d480ff01fc0f180f102c60cfc16682a90b86114c33186cb00460d9404a8fa880ff06a49124069a0fa03cc04981210d35015668c813b014601546f3405981e60ecc0784029858a079434981e301e600a40088059074e215c0348163067e0d1c5d2812a80d303c4079817d040200ec7ed801d012604546158de7015219244348e1680b3051c09d8dcf1c32015601d8fda80a7013c029402981e20b143498d5900aa0e9c162819d02fa080400580f101e634645e980c50caa19246a88d57079a35040eb80ad005201a46738869007602a202ac0f31a52002c0f18163027a00ec0c98cf88053051c014810100fe02cc0b1800b079e34d46858d19020202146ae8657078a0fac66881e31a32357432b8101001603c419f834100da075402a8d0f1aae164c02c85950ed6084c8a3817301360ab4358900d10e61f8204dc3090b860302042c00b03c6079468c8bd3040205f4078833f02c6016c15081d51a1e01640298d570b2a1974434830709ba1fbc7d285490206099a03fc147005202cc034c3e51a16346400583cf1a6a48441e287970c76192431a8d5701f603c4109822f00d6343a014c1471a81002e014828d001500a60058069005202141478377203e051c6e4400b80d200a40428d4117a609cc1bb800b00fe08ec0da407f840206d407984d708ae40d484d400b805202140348d4104e60ddc80f8bd3001601fc6ae82010136092203fc07f00523504139837700d20214064803f24d2079c261816512d10326379800b02d210040cb407f8016032403f8d5c819300a46a0827306ee2f4c03480850402037404dc03f044501fe0148d4104e60ddc04286f300fe0efc230858d01b901fe161800b005202140348d4104e60ddc80f8bd301ba00fc93480eb206a07041718206801700a4042806921363ddc01f800900161a42034c02900d235041408d5080d309bc1468eba80ab343c02c926c80a325f40c089d880530144106802880a300a42cc91090732014402a80bd04b603c414e8cf902de355a02ac29d19a901469478203006305e40cb402980fe00c40348051013603247a68e5102724b241ac8e11000601543ab8f5b030a080c24181e7026a40d43ea8dcd1ade38fc7c580290aaa14dc0d18f5504d621220c2c139259238441a48463026a373209cc28f1d89032604d928f1eb200241219268813700c404d407f806201a403f809b9d5e44241b0407f8b02080c19e82d7001600247aa809b0a6e0dec22d820e80d332bc647856f047101460188d351aa215bc2cc805108960dfa028c1690b3215bc5e9928f1eb23d341cc82030012343c66a838103ce01fc1f7818519a203241e5806900a2355a018c26f1a6a00c41348d4a806308f42478031209e0cfa018c23d03ce1f54685855d091e33e424680030906080c23b8bd3206a33447a680311a1e01543ab8f5b034609ac1148d59202604e211ec7f51a1e11e466a92c906b240cc67c80031aae0a5c110840915b208f453d433d867a1caa1a4c397072a14dc1a443619c0204ec69a433186620a041378d4686633afc1468d54863f080411d40db81b60a741468ea6852b08ec1298179074612f2103c2071605094e14a80f3063e094c26b81a70126426a18fc1df02d243a214ac179021e094e0c782030651073e0db81dd03c2073c7a540d380ae034a052c8bb014905ae0b5818305f908ee14c801d053206640f2823b063e270418f829903320a540f2836d022a2e3c90f86af15b21a7414c819903ca08ec14a8253065238240cc81e5051a0a640cc81e504760a541298cfe863f0a640cc81e5052a0db418f82bd06960d44164878b14de2dd42058ad2863f06640f28165053208ec14a825306da0ca44ec831f0d5e453c4d1869d1c110c7e90f8295853206640f2831f04760a5415e819903be09642f78af8863f066411d81df04b2060c4e082bd0bde26e218dc90706fd0a561ce8b0284a7487c095423b836e06640cb81df097908361488374839703cc078806d039641f4827845908ca008c02f852e839703cc078806d0666008c25e81770d7a017c04d82528243119476c86931e461af40bb87c5040244541f180a8810f10fc25e40138242004c08581cb1f02021c0ad831f250a008a0e5c10b00260484043815b063e4a1405c4087810e042e090865f0216072c0f3918f0045072e085865f0046048425e820102fa1bcc00081cb1f01042e00992c90241004e08580130de604840be865f041a08ec011800100ea094a11dc10b041a004c32f83290045059e12483610d21042e009865f041a04840be82010352076c0b38023047612f43fa810b22de07741f68ee3248908ee009865f041a0484379800102fa080401181e704a61734875821507ce002c77d4167852a079c0b3836f10de08ec2368187054a371414e8cea854b051c0998cfc852b0924437921522460c6a106c121209e1fb412440138026021a0e5c45700160f0a009c013078e0c7c0114013824208040be86f300020a541ca83970a82083400983e30d9e072c22f8166852b1bcc000812102fa0a5400990eb04a50a56090820102fa1bcc0008f550a820e941f3886283d7) (ReplayFast.packedGroup 6 0x1ea087c405020709c469b41018382467a07ec4050c92345206fcef31e3d02ee04c8e78815702ac0d34045808a00f405d4045808a037c09140f7891e04aa07ac3d1021d037e32b921680fb08ec03e40d38cae049a05dc6af06b633fa022c0bb008a39c205dc6450ca639ba050c343137901ee0508b03049e0aec03d80cd062e0bfc1a2834b16fe27041a78b8f14f604540c0832312d22b64357812b04761a746f68b7b048208640dd40a180f6060c18b89c080f71bcc0d481db171a2c0c0c6818312d2270445d818901e61a5450f8b5100f61a1c53d405180a206043b940878886021a04ac5c300df12f4129405d8cba08ea003c05d0cba08ec04a8cbf2096017432e859500de001c0d7409582ee017432e83a280bb32fc82585950626017404a9267000902562ca831302ee0c441328cbf2096165418980c1012a441c88240958d360c3440580c680bb16541898177062232fc82580950142076407980f100da01740fa40a182fe0a0c83e40958b2a0c4c65f904b02ee001410e80950ae2074c0d9817501a5025665f904b0b2a0c4c002802105ee08440ec403f807e12f41be8203090e027481a4091a30e07943f6407d83520e2c33480a101e501061f6800503d23ea404a90aa806703cc02080331f82050a019c041006607940d28f8300f900ce02082491e4a018c26180330d26061c4248d6d1fbe037c0484041806606dc10b80c70492170c16d88491e4605ec02081e0806700cc031c179062100ce01981db043606dc05d40338b860b3406382db006606dc031407d9fa21dc2019c0f30176092403e80c70066170c16680eb0cc6333c49380f503a20aa40e280f703ca02d207bc693030e07ec70c813b1ab103d645281dd1f5206cc0f4832703ca3f6c28e40338b860b3401981b7065a018e10b91dd02f60aa41248f2300820772019c5c3059a03ac063807d1e4a0b7416d80bb0cb600cc0f282b1034a3e0c89180f500c6069a019c0f3018e0b7c166883f04923c9403e85c30c76061c3e588871ac6249c36b8d991aca361401981f71b1e3ea46bd40bb81e6092406382df1e4a0b34075819903ca061c4248f230f9602ec07b815f0dad03de6d08d6501be072207ad123225a1aaa075c1c1038e00c206ed14f1059018e0328f3f00c60ae206ac1a90ccd029e17a828104de351204fc57921d20dec8c7800b013e0efc2fb831c813f463c00581db029e0c7200bc09f0362005a037c06f0781005e053896902f20c4400b8b50819b05e40d483a2814f0324066801105fe06a41a783231382029c0c08942819b2c0c0c689688193033406a80c917110356064842b12d103364b08b6f083e2d42064c411082625e2059cce104e2337a01ec03d15ba044c4e4404181ea010401240ad85223852054c1b70aed028e00e84c2813f06c45aa801712d5026e2ca9026811f00fc021824880ab0154146829d1bfd00e60788039117602fa042c1e701a901fe67d81471b5101c60998ce88073438401c406982f202741ab8069049101661cd8059051a371a034c03f07de0e0429d879480b309bc1cd4055831633ca024c1df208621bc26e803f00e100d60db8196805307940f38328801f003c138829d1a29003e689828d1cbd001e25e800581e203cc014800503c60794003800f007605740c98179012600d402c812124ea0e9a01ac6510c9e18f45e38d1f00d2346a007c1e3000a00a4003800f00aa03c404f81e30ca218f4325804919b62f145e1819b1a2e0eb42b1803503aa1b2c1e78d0d1a2a344c1f492110f2e1e8431a872d1fce01ac7c982d9034501560f1804a805b22ec84f400783c6001c007c36b01e203cc45d8093213e06cc1af8364800f00a400281e300aa0124003804b0ac600b407881e3018a066c365800f009e019c39a8f311eb63e4c2f282d3028e36cc1e7830a800f015400380f101e600a40f1803b0326024c02c813b03ca05e40f18193000a30846f586930c7a1f146f48069840221a40544055800e03c40798029000a078c02a803b0326194402cc0931176078c00e815d000a031400c812124ea06445d282ef068a00f41ad86af1c450156014800503c61944025c0c5003a0b8c83e88bb06aa00640c8400781e203cc014800503c60794003804b0ca20152025c029000a0794024804b00ab41f41d3404b805a03c40f180c503361b2c007804f00ce1cd47988f5b088a0c2c06683cf1b65003e0a38db4800f19e4062803b032622ec049869b000e0e9c3288049005a003c3a8873900ce012c026804f1bc641cc6ec400f8abe3e4c00785e506e500a607980f100da01541e483cf0cd2198c0d480292432114c95582cd038a08bc0e780c280ab078c2e1866302aa008a014c3651cea3ea2002c1e5000a0154079400580d2078c0f2807f10923c8c0bc80f301e200ec0c980050052065c18b80c303820d2c2568d5d02763872014c07f000a079442480f304a203dc07c815d012605e4034820100521c7c35f8059059a0cbc03b405983ca01fc079809301e20804424825101f205e4002806900521c7c35f84dd10d2078c01d819300b21c9c32481b8800b079442480f304a2057401d809301e23c8c062808522ea080431d817903c61b2c32e886901522f4c64e8caf09120012042c8bb05da199418b80c3045608c47ab407f81e6022c042807f03ca01a434981e301e2))) (q (q (ReplayFast.packedGroup 6 0x15c0948263056a016c08885bd037e48b441f81d905be0a4c84f802b051100ee00f801d01e20c3c41f4025804a007c00e80f1009e0c3a012c83f0039007e00e832b01e202c40798001004a011402a81bf245a20fc17381ef057213dc01d83ed003e114c2b5860500a60fdc882403b804a00740208055037e0cac41f82e705720b7c916804501e202c400091750ea600ec8828891062900ee079803b1f5240bc0ee9275022208dc130405581e202c41c74045804a007407880b101e600040f1804500b6015400085c303aa018202ac0f101620154000405b81e202c4000803500ab0e3c002404586563cfc7a0816d05ce0732012c0f301e20d9c00e832b055208d416f8096803b009400e804101e202c402280670051014e0208001062a054435081fc808b0e3c23a4029809a0004062802903c60f340958727008a04ec6f880531bc101166788d110c9200f2014c04f00f10096025801d808203c405880450cc6199c0ed800101e203cc036801d03ca465c02d8025020e1d4a00ec03501e60854078804d000203a401481e3040205f407b801d20ca150c74887ab054a13748a7844701f236aa022c00100c60134095804100d60154022813b0012034c125805c80d703cc07880010382054410b851b231a008c05c80930705015602080f101621c7c02a8067871e0b3202accbf02ee03c405885c9067501060338777069606840d4800101e202c407981790b92022c3c5831100aa010443a81c320c9019e3bb834b034206a407880b101e600040bc808b01960c448828055800222ec2e4878b00a900d6079803500450186195856b243608d40f780930c09016e07880f300da01348a383670002066402d83b70622090c0ab8177230e01840f4865f0416037c303405b85a2066407880f300da01348a3805b06ce000402b910502560fdc8c38575103e0cac0ab83b506f20184366871f016a3c7c32f80aa80ab181c002404f81e207b4079404d836e00040bc8245031203cc040808b05c203c405786dd0b920ebc03a80048097170c00040358122069a000c00100ce094c0bc809d01e603c4049806d0116017c012808710bd00060008253006a0134189818902b6150c088907d0d3640fc025400184a600d402683130312056c1d080ff0002012c0058247052a013c39f80a4809f03fc06d83130a86067416482cb06b615b4042404b8002012c0794035806a013600080228097012c0784035852a197c000800f01e603c40058113006a06f40eb81891176286c0fc804d051a09c4682404b837a00d60a9813d029201541b380b280530e3c1434001800200d402582530312413c02784d706660b5c1bf832700520cc2000c0010096062402784d7078e0dfc78c81f2806b06241dd804f03c200040258253209e135c19981cb05ae08ec38f82c906b500060c4804f00ce094c01a86f302fa042c000833301e2198c22b886909b900d60c483bb009e176c12e831b0cce077c07681dd045e00d413f404b81d61afc03782530312413c027806700d6077c0f384570016012c26e80f110d207ca037c189078d01ae0c4833280cf094c101831f00dd01960d4823a809f06d4129831f08ae027426b82e921350136683829d1c79010e05b8f508013010c0048e0b051a3402004c04f008601347028f59251e002414c9268809f010c70a826f1a01010e0268e0500860662026c363015a01341f280bd00ca0314680802f0b8606641e68e0b009e026c09680671c42375c39981d30c6a377c035821301f502f614e8d0080cb34040568065079a382c04d8e21009e00bc026810f017a101c6bb8def044e039470e89710cb240a42d0838904260e7c6ef40bd809a0f9405e8dd724221e6c3c280e305f502f6027804d07ca02b40e98ddf0b26038c0a0409b809e01341f280e302350196680804d021e02b41b182cf01ea0bac28081c100ca18fc04d8ddf1aee388411080cf0812052c49440ad815a385432a8dee815b02f40568e151a02013401783e51f1e16dc17840bd815a38541b1804d07ca043c6808023005e033c6bb86cb1c42160c3d1404d9a020a74017804d1bde089c70e819903c6032468083631c2a008c12b80bc819303141e68e0b0da63884003820a809b34040718d01005e0a741b1896107d238740cc81e3019201ec31d81031c2a008c2ad90731bbe1624026815882070f3432c8e0b080a3882021c3cf1c2a0f24705858703ca3404071823302a6010c6fe810307ca05a41b8822d032e35dc0db810d075203cc7d08efa821b100470e864b0912375c13e829e820705c41c18dd70aea12243258e1c817b41cc6ef4069862e004414d820302f204640f380690e3e14cc1928023017a047c02a810d0276040c6a1411f9e4a44540bc88090915046624781ea80d3079c1018335008e212c80d81ab004601a408f8f6c82270af403d410f8406078c1674049a08640d402440a783020b9202ec14513a1016602c8113098501660378253070a01740118457063e0a3402c82810c62043c6844059851a0e1402e806f04a6008c23180590632029c224819f03c207741408121055604646aa41218046094c09086670cd23e2404880ec824301bc0d4916f0599043e17483ba80bb0a34090805d021e01ea02ec05d00dd0486088812109ae0dfa090c06f04a604442dd80d9063e136c079411382ca) (ReplayFast.packedGroup 6 0xcd43059189001a1934180901b024a047411284bd050a20341fe808f112e0f7c1ff803704b1002600180010e79000e000800312a2058400089690002002400889248013002c000897912fa1844004895d10061da417f8ee5124e087c911892e80130004004897c8007000c00f800102d20b044be4003801600044bc8003003e0eac00786f512f5003e0008949000e00040b4800f0622085c4b891f712dd003e00a800b00020afa001c0091dca000a004c00b0002001c36d89790dea06541a6897a8007000449280070002000c1a689508007002c00089270db625e400f8003048625ec801896f05f20022001c0010132000a005c0070036001c0008019002e130c012800f02f2065c3798b230042007401382170026002c56383b906d1009e0158ac6803b00bc00e40218002001c00b8025164605e40cb86f30032130c00e8181004e26b4010802b87260e1c5864021800e085c04e8021004a0074013802b135900860038020803300b41ae8125003100be012870c805b009400780cd158d00ae19691dd01520abc08e880d02cd00a6003800108ae118c0244025831a0076000800f003a252200fc00112a10076000835d12a2000439e8001003a005c1ae812501d60724261801f048a0e4c250896f0af624f200ec0070002005c19682af02f604748ee81df0562085c0cb809d0772059c406831d0039007e000801712f5003e003800f003706a4018400f8002001c1458017003604c44a8800f098603ac04c8117039225f4082896f004a0ac2007c0070002006c4a8801712f60a2c098824312de05e40cb818f05660c44379897d013a13640c1893d124a0c141b78119018e042442c892f001e008c04f803f1dca096c493827700f5003e003800102f20c4404e818f0232065c00f865d0cbe06f4480800f236608fc8ad892680370634145802700362be2013c007030226b40bc81970de603ac5928ee51606280487e8a5b00e6333a012c0eb0d5e07948b78059059a3a340138dfa802f086c003c001005600940db81c1005a005c4be89252006045400386f3035a00a436b4007805a009400382ff2442005a014c02b00520344003402d800e06dc0e08203005a207c001402d8002001c01281b70382207c028402b800200941018007036e07041ae802b002d00a600382ff00520bdc0129223002d00a60008007004a080c0db81c1005200ae02880028053001c0f882f6804b000410184c2802f00040038203036e07043688002802b00044b44007800e00040db801513590026272841c80070374357812b1bda0384357812b1bda00241f28003002e0164704928f2066035200bcded000606a431d833905e2170c3da80d50ede00941098254800700044bc86550c9219447098e1f15d6000a004c12b0d5e00240008ded1c2619544bc80d503520ce400b8025042609543b687d1223d00960008e130e9602fc2cf80ee80131abc0958029004a0022014c5c300b238242c0812e8013000409586af12f200a400481a11bda19243288e1f0416000a014c00112f204ac35786571bd900960718cfe803f023c0ff401d8026002a00dc41300f5006600389ad000200560c68924800f0004053400583c601a2000c019000205e4188801b0312001c002838f077a45bc1828015011203c405887e105ee0304223803104be1afc3738076800f062400d88bb0032181c0ad8042800b0074045818900360064000817906220554002802105ee001c3bb8874800f00040028189003600640bc831102aa069c0038260803b062400d800102f23c9406b8391000a098200dc001003a006c04987e30065006e07580190036196c32e8019000205e4188815501e2069c01180b903ca00141c1838f0a6e14e4058863880370064000817906220554025801a803b00040bc83110352019404a807c803700d43344019803e03c4079806d009a0074061805f0036069c0008035000a078c0f98663018a024c051814d003226ac10482fc803f03c4079806d009a0074061805f0036069c0008035000a451c8228727004a09f40ee401b81e2013400e80f300da451c0618001003e006c014813f004a079416588488053012c00d8209003a020a012c07f027601c200dc0010b8622ec012801f01e203cc036804d003a451c00d8001031205e4188802902d61afc0e080b7065e040410b818f014a181c1518275067e001413d8076805303c4079806d009a00740c48025003e451c00d8001027e00a40f282c704d9009600f804d003a0004012833702d60b3408885bd01b222ec0c480f3003a00a4182809724ce081413c4025917602dc0128189005303c4079806d009a00748a380a50c0e355c09d8e16804b00040e08217016e03c4079806d009a0074061805f04fe451c82281790126032c18880a50c0e0d84012813b007a03f405040258002031467c8ddb1bce00bc181401f81e203cc036804d003a451c000801f0b861c9c012816b016e0cbc45d80930052029430382b6804b03c4079806d009a00748a380010b861c9c82281d904fe0d440ce904100720bf4014909f0fc6053432483b0803f03c4079806d009a007413f9045000207642e185bd005a03c4079806d009a00748a38727208a000477591df1d8e05ac0e086f102f220d418886b0803b03cc078804d000202c400e832b003e00940f1803b06ce)) (q (ReplayFast.packedGroup 2 0x2582001c007011a001c005800100060ce40b48979001200347728927049a00140cb871f05e60c9419680e701821abc05d40058002002c002400d800e002c00486bf066a00340f381e500520a140238022801b000c004800d0c9a06ac007800100160ce41668693086225e4493824d026e396a007c001000e) (ReplayFast.packedGroup 1 0x800b1fba002c000801100062c7420f8b0280070634000c00112d2002c000800306a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26035 : (runProg 6 (evenMask 217) (s26035,get4 s26035 0) p26035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h68 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1119,(R (R Z5461 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z6164,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z7357,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z275 78),Z4422,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1349,(R (R Z5569 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨Z2965,(R Z7687 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R Z4700 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1530 93),(R Z5728 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z6778 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3278⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5217,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1762,(R Z5826 u103 103),Z1762,Z1762⟩,⟨Z2575,Z7106,Z2575,Z2575⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4038 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5489,Z1167,Z1167⟩,⟨(R u40 Z2041 40),(R Z6248 u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2815,Z7394,Z2815,Z2815⟩⟩,⟨⟨Z308,Z4510,Z308,Z308⟩,⟨Z1389,(R (R Z5614 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3037,Z7735,Z3037,Z3037⟩⟩,⟨⟨Z555,Z4779,Z555,Z555⟩,⟨(R u29 Z1569 29),Z5749,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,(R Z6829 u68 68),Z2467,Z2467⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z906 u20 20),Z5254,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1819 40),(R (R Z5863 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2614 113),Z7171,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1204,Z5520,Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z6384,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2846 40),Z7553,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z351 u103 103),Z4568,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u12 Z1419 12),Z5654,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6684,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7789,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),Z4840,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u16 Z1626 16),(R (R Z5780 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2511 113),(R Z6851 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R u84 Z968 84),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1835 40),(R Z5980 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u84 Z2670 84),Z7245,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4358 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z5543 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R Z6449 u88 88),Z2176,Z2176⟩,⟨(R Z2887 u104 104),(R Z7648 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 Z370 16),Z4618,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1488 93),Z5697,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z6755 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3235⟩,⟨⟨(R u78 Z717 78),(R (R Z4873 u60 60) u124 124),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5803,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6881 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5425,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z6056 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z7332 u88 88),Z2748,Z2748⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z5467,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1987 40),(R Z6188 u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2785,Z7368,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z282 78),Z4450,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1356,(R (R Z5578 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2220,Z6536,Z2220,Z2220⟩,⟨Z2989,Z7699,Z2989,Z2989⟩⟩,⟨⟨(R u78 Z502 78),Z4714,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5733,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2396 45),(R Z6800 u68 68),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3292⟩,⟨⟨(R u16 Z786 16),Z5226,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7117 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R (R Z5500 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u40 Z2045 40),Z6272,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2822,(R Z7501 u88 88),Z2822,Z2822⟩⟩,⟨⟨Z322,(R Z4524 u103 103),Z322,Z322⟩,⟨Z1394,(R (R Z5622 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u12 Z2251 12),Z6636,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,Z7748,Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),(R Z4818 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5753 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2484 u80 80),(R Z6834 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3319⟩,⟨⟨(R u84 Z921 84),Z5263,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u40 Z1823 40),(R (R Z5867 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2626,Z7184,Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4326,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1211,Z5526,Z1211,Z1211⟩,⟨Z2136,Z6400,Z2136,Z2136⟩,⟨(R u40 Z2850 40),Z7581,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4580 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1444 84),(R (R Z5669 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),Z6700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,Z7828,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4846 u60 60) u124 124),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5786 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6863 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨(R u84 Z972 84),Z5299,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1846,(R Z5988 u68 68),Z1846,Z1846⟩,⟨(R u49 Z2682 49),Z7260,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4370,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z5549,Z1304,Z1304⟩,⟨Z2180,(R Z6468 u88 88),Z2180,Z2180⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7659 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1495 93),Z5704,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z6760 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3258⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4880 u60 60) u103 103) u124 124),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1734,(R (R Z5808 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6956,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩,⟨⟨(R u93 Z1076 93),Z5429,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1936 40),Z6080,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2755,(R Z7339 u88 88),Z2755,Z2755⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u88 88),Z5472,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2033 40),Z6216,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2795,Z7383,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z287 78),Z4466,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1370,(R (R Z5585 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2225,Z6556,Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z7714,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4724 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1554 29),Z5739,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R (R Z6818 u68 68) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3299⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5232 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1799,(R (R Z5840 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z7138,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,(R (R Z5506 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u40 Z2050 40),Z6288,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2835,(R Z7506 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z332,(R (R Z4542 u60 60) u124 124),Z332,Z332⟩,⟨Z1406,(R Z5628 u103 103),Z1406,Z1406⟩,⟨Z2269,Z6660,Z2269,Z2269⟩,⟨(R Z3049 u124 124),Z7761,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,Z4825,Z564,Z564⟩,⟨(R u93 Z1593 93),Z5760,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6841 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩,⟨⟨(R u84 Z925 84),Z5278,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1827,Z5871,Z1827,Z1827⟩,⟨(R Z2651 u20 20),(R Z7227 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1221,Z5531,Z1221,Z1221⟩,⟨Z2154,Z6416,Z2154,Z2154⟩,⟨(R u40 Z2856 40),Z7618,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4590 u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1470 29),Z5676,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z6726 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,Z7833,Z3205,Z3205⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4856 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6869 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R u84 Z1017 84),(R (R Z5307 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6008 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4386,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5557,Z1322,Z1322⟩,⟨Z2186,(R Z6484 u88 88),Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R Z7677 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4662 u60 60) u124 124),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),(R Z5717 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6768 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨Z750,(R (R Z4891 u60 60) u124 124),Z750,Z750⟩,⟨Z1750,Z5812,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3563⟩,⟨⟨Z1091,Z5438,Z1091,Z1091⟩,⟨Z1960,Z6096,Z1960,Z1960⟩,⟨Z2764,Z7344,Z2764,Z2764⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z5477,Z1155,Z1155⟩,⟨(R u40 Z2037 40),Z6240,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2807,Z7389,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z291 78),Z4500,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1381,Z5599,Z1381,Z1381⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7725,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z528,Z4732,Z528,Z528⟩,⟨(R u29 Z1565 29),Z5745,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z6824 u68 68) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5244 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R Z5513 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2056 40),Z6364,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z2839 u103 103),(R Z7510 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z347,Z4552,Z347,Z347⟩,⟨Z1412,(R (R Z5644 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2289 u124 124),Z6676,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7780,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),Z4833,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1606,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6845 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R Z959 u20 20),(R (R Z5282 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1831 40),(R Z5956 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2660,(R Z7233 u88 88),Z2660,Z2660⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4346,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5538,Z1254,Z1254⟩,⟨Z2166,Z6436,Z2166,Z2166⟩,⟨Z2867,(R Z7636 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z365,(R (R Z4610 u60 60) u124 124),Z365,Z365⟩,⟨(R u29 Z1483 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R Z6748 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7844,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z585 12),Z4864,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5797,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6875 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5311 u60 60) u124 124),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6024 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2734,(R Z7320 u88 88),Z2734,Z2734⟩,Z3818⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4408,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,(R Z5562 u103 103),Z1336,Z1336⟩,⟨Z2197,Z6500,Z2197,Z2197⟩,⟨Z2946,(R Z7683 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4686,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6774 u68 68),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3268⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4898 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1755,(R Z5819 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7083 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩,⟨⟨Z1108,Z5449,Z1108,Z1108⟩,⟨Z1970,Z6132,Z1970,Z1970⟩,⟨Z2774,Z7350,Z2774,Z2774⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z5464,Z1127,Z1127⟩,⟨(R Z1976 u104 104),Z6172,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,Z7360,Z2782,Z2782⟩⟩,⟨⟨Z276,Z4432,Z276,Z276⟩,⟨Z1353,(R (R Z5574 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2217,Z6525,Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z7688,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4706,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1531 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3279⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5218,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1763,(R Z5828 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z7114 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1171,(R (R Z5491 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u40 Z2042 40),Z6252,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2817,Z7395,Z2817,Z2817⟩⟩,⟨⟨Z309,Z4516,Z309,Z309⟩,⟨Z1390,Z5616,Z1390,Z1390⟩,⟨Z2243,Z6596,Z2243,Z2243⟩,⟨Z3038,Z7736,Z3038,Z3038⟩⟩,⟨⟨Z556,Z4780,Z556,Z556⟩,⟨(R u93 Z1580 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,(R Z6830 u68 68),Z2473,Z2473⟩,Z3314⟩,⟨⟨(R Z907 u20 20),(R (R Z5255 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,Z5864,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7177,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z5522,Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z6388,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z7559,Z2847,Z2847⟩⟩,⟨⟨(R Z352 u103 103),Z4575,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1425 12),(R Z5655 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2301 45),Z6688,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7796,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4841 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1628,(R (R Z5783 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2512 113),(R Z6852 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩,⟨⟨(R u84 Z969 84),(R Z5291 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1836 40),(R (R Z5981 u68 68) u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u84 Z2673 84),Z7248,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4362,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5544,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z6452 u88 88),Z2177,Z2177⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7649 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z4634 u103 103),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨(R u93 Z1490 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z6757 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4874,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1712,(R (R Z5804 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z6889 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3530⟩,⟨⟨Z1042,Z5426,Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z6060,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,(R Z7334 u88 88),Z2749,Z2749⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z5469,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z6196,Z1996,Z1996⟩,⟨Z2786,Z7369,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4458 u60 60) u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1360,Z5580,Z1360,Z1360⟩,⟨Z2222,Z6544,Z2222,Z2222⟩,⟨Z2990,Z7700,Z2990,Z2990⟩⟩,⟨⟨(R u78 Z503 78),Z4716,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1535 93),Z5734,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),(R Z6801 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3293⟩,⟨⟨(R u16 Z787 16),(R Z5227 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1786,(R Z5833 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2587 49),Z7125,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,Z5501,Z1190,Z1190⟩,⟨(R u40 Z2046 40),Z6276,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2828,(R Z7502 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z323,Z4532,Z323,Z323⟩,⟨Z1395,Z5623,Z1395,Z1395⟩,⟨(R u12 Z2255 12),Z6640,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3046 u124 124),Z7751,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4821,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1590 93),Z5757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6835 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3320⟩,⟨⟨(R u84 Z922 84),Z5264,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1824 40),Z5868,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2628,Z7185,Z2628,Z2628⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1215,Z5527,Z1215,Z1215⟩,⟨Z2145,(R Z6404 u88 88),Z2145,Z2145⟩,⟨(R u40 Z2852 40),Z7585,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u16 Z358 16),Z4584,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1450 84),(R Z5672 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),Z6708,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,Z7829,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4850,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5787 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R Z6864 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨Z979,(R (R Z5300 u60 60) u124 124),Z979,Z979⟩,⟨Z1847,(R Z5992 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7275,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3773⟩⟩,⟨⟨⟨Z218,Z4378,Z218,Z218⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,⟨Z2182,(R Z6472 u88 88),Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z7670 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4642 u103 103),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u93 Z1497 93),(R Z5709 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6761 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3259⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4882 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1735,Z5809,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z6979 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩,⟨⟨(R u93 Z1077 93),Z5433,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1937 40),Z6084,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2757,(R Z7340 u88 88),Z2757,Z2757⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z5473 u103 103),Z1148,Z1148⟩,⟨(R u40 Z2034 40),Z6220,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2796,Z7386,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z288 78),Z4472,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1374,Z5586,Z1374,Z1374⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,⟨(R Z2995 u124 124),Z7715,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4726 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1555 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R (R Z6819 u68 68) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5234,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R (R Z5844 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z7139,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2052 40),Z6292,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2836 u103 103),(R Z7507 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z334,(R (R Z4544 u60 60) u124 124),Z334,Z334⟩,⟨Z1407,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨Z2270,Z6664,Z2270,Z2270⟩,⟨(R Z3050 u124 124),Z7776,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4827,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1594 93),(R Z5762 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),(R Z6842 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3351⟩,⟨⟨Z934,Z5279,Z934,Z934⟩,⟨Z1828,(R (R Z5872 u60 60) u124 124),Z1828,Z1828⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7228 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1224 u20 20),Z5533,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2156,Z6424,Z2156,Z2156⟩,⟨(R u40 Z2857 40),Z7625,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z4592 u103 103),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u29 Z1473 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z6736 u68 68) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z7835,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4857,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5794 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6871 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨(R u84 Z1019 84),Z5308,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6012 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2720 113),Z7286,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4392 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5558,Z1327,Z1327⟩,⟨Z2187,(R Z6488 u88 88),Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R Z7678 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4664 u60 60) u124 124),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1504 29),Z5719,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z6769 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3264⟩,⟨⟨Z767,(R (R Z4895 u60 60) u124 124),Z767,Z767⟩,⟨Z1751,(R (R Z5814 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R Z7056 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩,⟨⟨Z1095,Z5439,Z1095,Z1095⟩,⟨Z1967,Z6116,Z1967,Z1967⟩,⟨Z2771,Z7346,Z2771,Z2771⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R (R Z5478 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u40 Z2038 40),Z6244,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2810,Z7390,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4502 u60 60) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨Z2999,Z7731,Z2999,Z2999⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨(R u29 Z1566 29),Z5746,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z6825 u68 68) u88 88),Z2435,Z2435⟩,Z3310⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5249,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,(R (R Z5857 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4234,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z5515,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6368,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z7511 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u103 103),Z4556,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1413,Z5646,Z1413,Z1413⟩,⟨(R (R Z2291 u76 76) u124 124),Z6680,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7782,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4834,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u16 Z1623 16),(R Z5767 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2508 113),(R Z6846 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨(R Z960 u20 20),Z5283,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,(R Z5960 u68 68),Z1832,Z1832⟩,⟨(R u84 Z2661 84),(R Z7234 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4350,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨Z2868,(R Z7640 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4612 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z6752 u68 68) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7845,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4865 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5798,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6876 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5418,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z6028 u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2742,Z7327,Z2742,Z2742⟩,Z3823⟩⟩,⟨⟨⟨Z247,(R (R Z4410 u60 60) u124 124),Z247,Z247⟩,⟨Z1345,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2198,Z6512,Z2198,Z2198⟩,⟨Z2952,(R Z7684 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),Z5723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6775 u68 68),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3272⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4901 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1759,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z7092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩,⟨⟨Z1111,Z5455,Z1111,Z1111⟩,⟨(R Z1971 u104 104),Z6136,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z7351,Z2775,Z2775⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1131,(R Z5465 u103 103),Z1131,Z1131⟩,⟨(R u40 Z1983 40),Z6180,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2783,Z7361,Z2783,Z2783⟩⟩,⟨⟨Z277,(R Z4438 u103 103),Z277,Z277⟩,⟨Z1354,Z5576,Z1354,Z1354⟩,⟨Z2218,Z6528,Z2218,Z2218⟩,⟨Z2978,Z7691,Z2978,Z2978⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4710 u60 60) u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5730 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2394 45),(R Z6796 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3280⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z5219 u60 60) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1765,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z7115 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R (R Z5496 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u40 Z2043 40),Z6256,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2818,Z7397,Z2818,Z2818⟩⟩,⟨⟨Z310,Z4520,Z310,Z310⟩,⟨Z1391,Z5620,Z1391,Z1391⟩,⟨(R u12 Z2246 12),Z6600,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3042,Z7738,Z3042,Z3042⟩⟩,⟨⟨Z557,(R (R Z4781 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1581 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),(R Z6832 u68 68),(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R Z3315 u124 124)⟩,⟨⟨Z908,Z5259,Z908,Z908⟩,⟨Z1821,Z5865,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7181,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,Z5523,Z1209,Z1209⟩,⟨(R u109 Z2128 109),Z6392,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2848 40),(R Z7575 u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨Z1440,Z5658,Z1440,Z1440⟩,⟨(R u45 Z2308 45),Z6692,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,Z7818,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z575 12),Z4844,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1639,Z5784,Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z6853 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩,⟨⟨(R u84 Z970 84),(R (R Z5295 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1837 40),(R (R Z5983 u68 68) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2675 u124 124),Z7254,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4364,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z5547,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R Z6456 u88 88),Z2178,Z2178⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7657 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4636 u103 103),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u93 Z1492 93),Z5701,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6758 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3242⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4878 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1723,Z5805,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6898,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨(R u29 Z1044 29),Z5427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨Z2750,(R Z7337 u88 88),Z2750,Z2750⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2031 40),Z6200,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2787,Z7379,Z2787,Z2787⟩⟩,⟨⟨Z285,(R (R Z4460 u60 60) u124 124),Z285,Z285⟩,⟨Z1368,(R (R Z5581 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2223,Z6548,Z2223,Z2223⟩,⟨Z2991,Z7703,Z2991,Z2991⟩⟩,⟨⟨(R u78 Z504 78),Z4718,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5735 u60 60) u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2398 45),(R (R Z6806 u68 68) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3294⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5230,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1788,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z7126,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,Z5502,Z1191,Z1191⟩,⟨(R u40 Z2047 40),Z6280,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2831,(R Z7503 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z328,Z4534,Z328,Z328⟩,⟨Z1396,(R Z5626 u103 103),Z1396,Z1396⟩,⟨(R u12 Z2257 12),Z6652,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3047 u124 124),Z7752,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4822,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6836 u68 68),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3328⟩,⟨⟨(R u84 Z923 84),(R (R Z5265 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1825 40),(R (R Z5869 u60 60) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2649 u60 60),Z7187,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4330,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1216,Z5528,Z1216,Z1216⟩,⟨Z2150,Z6408,Z2150,Z2150⟩,⟨Z2853,Z7586,Z2853,Z2853⟩⟩,⟨⟨Z359,Z4586,Z359,Z359⟩,⟨(R (R Z1462 u76 76) u124 124),Z5674,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),Z6712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,Z7831,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z579 12),Z4852,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1655 u80 80),(R Z5790 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6865 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z980,Z5303,Z980,Z980⟩,⟨Z1852,(R Z5996 u68 68),Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z7278,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5554,Z1316,Z1316⟩,⟨Z2183,(R Z6476 u88 88),Z2183,Z2183⟩,⟨Z2916,(R Z7673 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4644 u103 103),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5712,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2358 109),(R Z6763 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3260⟩,⟨⟨Z724,Z4884,Z724,Z724⟩,⟨Z1736,Z5810,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6989,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩,⟨⟨(R u93 Z1082 93),Z5434,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z6088,Z1956,Z1956⟩,⟨Z2762,(R Z7341 u88 88),Z2762,Z2762⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1149,Z5475,Z1149,Z1149⟩,⟨(R u40 Z2035 40),Z6228,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2797,Z7387,Z2797,Z2797⟩⟩,⟨⟨Z289,Z4476,Z289,Z289⟩,⟨Z1377,Z5593,Z1377,Z1377⟩,⟨Z2233,Z6564,Z2233,Z2233⟩,⟨(R Z2996 u124 124),Z7716,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4728 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),Z5743,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z6820 u68 68) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z5847 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z7143,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),Z5509,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2053 40),Z6352,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2837 u103 103),(R Z7508 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z340,Z4548,Z340,Z340⟩,⟨Z1408,Z5633,Z1408,Z1408⟩,⟨Z2273,Z6668,Z2273,Z2273⟩,⟨Z3051,Z7777,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z567 12),Z4829,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1595 93),(R Z5763 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6843 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨Z936,Z5280,Z936,Z936⟩,⟨(R u40 Z1829 40),Z5886,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7229 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4338 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1226 u20 20),(R Z5534 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨(R u40 Z2859 40),Z7628,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 Z363 40),Z4606,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u29 Z1474 29),(R Z5681 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6743 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z7836,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4858,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1659,(R Z5795 u103 103),Z1659,Z1659⟩,⟨Z2522,(R Z6872 u68 68),Z2522,Z2522⟩,Z3498⟩,⟨⟨(R u84 Z1024 84),Z5309,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1868 u68 68),(R Z6016 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2726 113),(R Z7308 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4402,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,(R Z5560 u103 103),Z1328,Z1328⟩,⟨Z2188,(R Z6492 u88 88),Z2188,Z2188⟩,⟨(R u113 Z2934 113),(R Z7680 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4682 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6770 u68 68),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3266⟩,⟨⟨Z768,Z4896,Z768,Z768⟩,⟨Z1753,(R (R Z5815 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z7066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩,⟨⟨Z1096,Z5441,Z1096,Z1096⟩,⟨Z1968,(R Z6124 u88 88),Z1968,Z1968⟩,⟨Z2772,Z7348,Z2772,Z2772⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R Z5482 u103 103),Z1160,Z1160⟩,⟨(R u40 Z2039 40),(R Z6245 u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2811,Z7391,Z2811,Z2811⟩⟩,⟨⟨Z296,(R (R Z4504 u60 60) u124 124),Z296,Z296⟩,⟨Z1384,(R (R Z5605 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2238,Z6584,Z2238,Z2238⟩,⟨Z3018,Z7732,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R (R Z6827 u68 68) u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5860 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z7168,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4242 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,Z5516,Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z6376,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2843 40),Z7522,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4558 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1414,(R (R Z5647 u60 60) u124 124),Z1414,Z1414⟩,⟨(R (R Z2292 u76 76) u124 124),Z6681,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7784,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4835 u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1624,(R (R Z5771 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2509 113),(R Z6849 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3365⟩,⟨⟨Z962,(R Z5286 u103 103),Z962,Z962⟩,⟨Z1833,(R Z5968 u68 68),Z1833,Z1833⟩,⟨(R u84 Z2664 84),Z7241,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4354,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5541,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨Z2871,(R Z7641 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z367 16),Z4614,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1485 93),Z5694,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6753 u68 68),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3216,Z7846,Z3216,Z3216⟩⟩,⟨⟨(R u78 Z714 78),Z4866,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5799 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6877 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5419,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u45 Z1886 45),Z6048,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2743,Z7330,Z2743,Z2743⟩,Z3825⟩⟩,⟨⟨⟨Z263,Z4418,Z263,Z263⟩,⟨Z1347,(R Z5564 u103 103),Z1347,Z1347⟩,⟨Z2204,Z6516,Z2204,Z2204⟩,⟨Z2953,(R Z7685 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),Z5724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R Z6776 u68 68),Z2382,Z2382⟩,Z3273⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4902 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1760,(R Z5824 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R Z7095 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩,⟨⟨Z1114,Z5459,Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z6148,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,Z7352,Z2776,Z2776⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5466,Z1140,Z1140⟩,⟨(R u40 Z1984 40),Z6184,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2784,Z7363,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z281 78),Z4446,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1355,Z5577,Z1355,Z1355⟩,⟨Z2219,Z6532,Z2219,Z2219⟩,⟨Z2979,Z7698,Z2979,Z2979⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4712 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1533 93),(R Z5731 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R Z6797 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3284⟩,⟨⟨(R u16 Z785 16),Z5220,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1770,(R Z5831 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R Z7116 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z4048,Z35,Z35⟩,⟨Z1173,Z5499,Z1173,Z1173⟩,⟨(R u40 Z2044 40),Z6260,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2820,(R Z7489 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z320,(R Z4522 u103 103),Z320,Z320⟩,⟨Z1392,Z5621,Z1392,Z1392⟩,⟨(R u12 Z2249 12),Z6632,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3043,Z7739,Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4810 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1582 93),Z5752,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6833 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u84 Z920 84),(R Z5260 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,(R (R Z5866 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7183,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨Z1210,(R Z5524 u103 103),Z1210,Z1210⟩,⟨Z2133,Z6396,Z2133,Z2133⟩,⟨Z2849,(R Z7577 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z354,(R (R Z4578 u60 60) u124 124),Z354,Z354⟩,⟨(R u84 Z1441 84),(R (R Z5660 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),Z6696,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,Z7825,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4845,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1645,Z5785,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z6854 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩,⟨⟨(R u84 Z971 84),Z5298,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R (R Z5984 u68 68) u88 88),Z1838,Z1838⟩,⟨Z2681,Z7259,Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4366,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1299 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R Z6460 u88 88),Z2179,Z2179⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7658 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u93 Z1493 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6759 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3246⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4879 u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1733,Z5807,Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R Z6947 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩,⟨⟨(R u93 Z1070 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1925 40),Z6068,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2754,(R Z7338 u88 88),Z2754,Z2754⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),Z5471,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2032 40),Z6212,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2792,Z7380,Z2792,Z2792⟩⟩,⟨⟨Z286,Z4462,Z286,Z286⟩,⟨Z1369,(R (R Z5584 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z7712,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4722 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z6813 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3298⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5231,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1789,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z7134,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R (R Z5503 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u40 Z2049 40),Z6284,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2834 u103 103),(R Z7505 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z331,Z4538,Z331,Z331⟩,⟨Z1402,(R Z5627 u103 103),Z1402,Z1402⟩,⟨(R u12 Z2260 12),Z6656,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3048 u124 124),Z7754,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4823 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1592 93),Z5759,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6839 u68 68),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3333⟩,⟨⟨(R u84 Z924 84),(R (R Z5274 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1826,(R (R Z5870 u60 60) u124 124),Z1826,Z1826⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7203 u88 88),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4332,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1217,(R (R Z5529 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2151,Z6412,Z2151,Z2151⟩,⟨(R u40 Z2854 40),Z7616,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u40 Z360 40),Z4588,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1469 29),Z5675,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R (R Z6719 u68 68) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z7832,Z3199,Z3199⟩⟩,⟨⟨(R u12 Z580 12),Z4854,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5791 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6867 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩,⟨⟨Z988,(R (R Z5304 u60 60) u124 124),Z988,Z988⟩,⟨Z1858,(R Z6004 u68 68),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7284,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4384,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R Z5556 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2185,(R Z6480 u88 88),Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R Z7674 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4648 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6767 u68 68) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3261⟩,⟨⟨(R u16 Z729 16),(R (R Z4886 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1749,(R (R Z5811 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z7022,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3551⟩,⟨⟨(R u93 Z1083 93),Z5437,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨Z2763,(R Z7342 u88 88),Z2763,Z2763⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z5476,Z1154,Z1154⟩,⟨(R u40 Z2036 40),Z6232,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2803,Z7388,Z2803,Z2803⟩⟩,⟨⟨(R u78 Z290 78),Z4490,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,(R (R Z5595 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2235,Z6568,Z2235,Z2235⟩,⟨Z2997,Z7721,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z522 12),Z4730,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z6823 u68 68) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3305⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z5850 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z7152,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),Z5511,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2055 40),(R Z6356 u88 88),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2838 u103 103),(R Z7509 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z343,Z4550,Z343,Z343⟩,⟨Z1409,(R (R Z5640 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2279,Z6672,Z2279,Z2279⟩,⟨Z3105,Z7779,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z568 12),(R Z4830 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1604,(R Z5764 u103 103),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z6844 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R Z958 u20 20),Z5281,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1830 40),Z5942,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7232 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4340 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1227 u20 20),Z5537,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2164,Z6432,Z2164,Z2164⟩,⟨(R u40 Z2860 40),Z7629,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R u16 Z364 16),Z4608,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1477 29),(R Z5682 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6746 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7839,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4863,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5796,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6874 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R u84 Z1030 84),(R (R Z5310 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6020 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2731,Z7319,Z2731,Z2731⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4406,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R Z5561 u103 103),Z1330,Z1330⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨Z2942,(R Z7681 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4684 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5721,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z6772 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3267⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4897,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1754,(R Z5818 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z7067,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3569⟩,⟨⟨Z1107,Z5444,Z1107,Z1107⟩,⟨Z1969,Z6128,Z1969,Z1969⟩,⟨Z2773,Z7349,Z2773,Z2773⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1165,Z1165⟩,⟨(R u40 Z2040 40),(R Z6247 u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2812,Z7393,Z2812,Z2812⟩⟩,⟨⟨Z300,Z4506,Z300,Z300⟩,⟨Z1385,(R Z5609 u103 103),Z1385,Z1385⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨(R Z3023 u60 60),Z7734,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,(R Z4776 u103 103),Z551,Z551⟩,⟨(R u29 Z1568 29),Z5748,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R (R Z6828 u68 68) u88 88),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,(R Z3312 u124 124)⟩,⟨⟨Z883,Z5253,Z883,Z883⟩,⟨Z1818,(R (R Z5861 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7169,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4244 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R (R Z5518 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z6380,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z7552,Z2844,Z2844⟩⟩,⟨⟨(R Z350 u103 103),(R Z4560 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u12 Z1416 12),Z5648,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6683,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7785,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4838,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u16 Z1625 16),(R (R Z5776 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2510 113),(R Z6850 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3373⟩,⟨⟨(R u84 Z967 84),(R Z5288 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R Z5976 u68 68),Z1834,Z1834⟩,⟨(R u84 Z2667 84),Z7243,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4356,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5542,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z6448,Z2175,Z2175⟩,⟨Z2877,(R Z7643 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4616,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u93 Z1486 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6754 u68 68),Z2329,Z2329⟩,Z3234⟩,⟨⟨(R u78 Z715 78),Z4869,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5800,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6880 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3527⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5421,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u109 Z1905 109),Z6052,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2745,Z7331,Z2745,Z2745⟩,Z3830⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4420,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1348,Z5567,Z1348,Z1348⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨Z2956,(R Z7686 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4698 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5727 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2383 45),(R Z6777 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3274⟩,⟨⟨(R Z776 u77 77),Z5213,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1761,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨Z2574,Z7105,Z2574,Z2574⟩,Z3578⟩,⟨⟨Z1117,Z5460,Z1117,Z1117⟩,⟨(R Z1973 u104 104),Z6156,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,Z7353,Z2780,Z2780⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26035 ok26035)
